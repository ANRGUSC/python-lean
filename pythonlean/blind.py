"""A repository-disjoint comparison. Never import the target package."""

import argparse
import ast
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from . import DEPS, ROOT
from .bench import measure
from .compiler import Unsupported
from .corpus import save
from .packages import Packages, Current, HEADER
from .refine import HEADER as PREVIOUS
from .transfer import check_batch, load_definition

PINS = json.loads((ROOT / "benchmark/blind/repos.json").read_text())
OUT = Path("results/blind")
METHODS = ["current", "packages", "leanfran", "py2lean"]


def checkout(repo):
    sha, sub = PINS[repo]
    folder = DEPS / "blind" / repo
    folder.mkdir(parents=True, exist_ok=True)

    def git(*args):
        return subprocess.check_output(["git", "-C", folder, *args])

    if not (folder / ".git").exists():
        git("init", "-q")
    if subprocess.run(
        ["git", "-C", folder, "cat-file", "-e", sha], stderr=subprocess.DEVNULL
    ).returncode:
        git("fetch", "-q", "--depth=1", f"https://github.com/{repo}.git", sha)
    files = git("ls-tree", "-rz", "--name-only", sha, "--", sub).decode().split("\0")
    files = [p for p in files if p.endswith(".py")]
    if not files:
        raise ValueError("empty root " + repo)
    for p in sorted(files):
        yield p, git("show", sha + ":" + p)


def subjects(split):
    for i, repo in enumerate(PINS):
        if split != "all" and split != str(i):
            continue
        for path, data in checkout(repo):
            tree = ast.parse(data)
            parents = {c: p for p in ast.walk(tree) for c in ast.iter_child_nodes(p)}
            for f in ast.walk(tree):
                if not isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    continue
                # Identical isolated definition for all four tools. Keep decorators.
                source = ast.unparse(f) + "\n"
                isolated = ast.parse(source)
                node = isolated.body[0]
                if ast.dump(node) != ast.dump(f):
                    raise ValueError((repo, path, f.lineno, "roundtrip"))
                ident = f"b{i}x" + sha256(f"{path}:{f.lineno}".encode()).hexdigest()[:15]
                yield (
                    dict(
                        id=ident,
                        project=repo,
                        file=path,
                        line=f.lineno,
                        name=f.name,
                        scope=type(parents[f]).__name__,
                        source=source,
                        calls=[],
                        digest=sha256(data).hexdigest(),
                    ),
                    None,
                    isolated,
                    node,
                )


def ours(method, items):
    cls, pre = (Packages, HEADER) if method == "packages" else (Current, PREVIOUS)
    rows, ready = [], []
    for info, _, tree, f in items:
        rec = dict(id=info["id"], project=info["project"])
        rows.append(rec)
        try:
            if not isinstance(f, ast.FunctionDef):
                raise Unsupported("async")
            compiler = cls(tree, f)
            code = compiler.generate(info["id"])
        except Unsupported as e:
            rec.update(status="translator rejection", diagnostic=str(e))
        except Exception as e:
            rec.update(status="tool error", diagnostic=type(e).__name__)
        else:
            try:
                # The existing gate constructs the isolated definition only.
                # It strips defaults and annotations and never invokes the function.
                load_definition(tree, compiler.f, compiler)
            except (Unsupported, SyntaxError, ValueError, TypeError) as e:
                rec["gate"] = str(e)
            ready.append((rec, code))

    def check(batch):
        if not batch:
            return
        keys = [r["id"] for r, _ in batch]
        path = OUT / (method + "-" + keys[0] + ".lean")
        try:
            check_batch([c for _, c in batch], pre, path, keys)
        except (RuntimeError, ValueError, subprocess.TimeoutExpired) as e:
            if len(batch) == 1:
                batch[0][0].update(status="Lean error", diagnostic=type(e).__name__)
                return
            mid = len(batch) // 2
            check(batch[:mid])
            check(batch[mid:])
        else:
            for r, code in batch:
                r.update(
                    status="elaborated",
                    certified="gate" not in r,
                    sha256=sha256(code.encode()).hexdigest(),
                )

    for i in range(0, len(ready), 50):
        check(ready[i : i + 50])
    return rows


def worker(method, split, path):
    items = list(subjects(split))
    if method in METHODS[:2]:
        rows = ours(method, items)
    else:
        from . import competitors as c

        c.subjects = lambda _: iter(items)
        c.DEST = OUT
        c.translations(method, split)
        rows = json.loads(path.read_text())["rows"]
    if not items or len(set(r["id"] for r in rows)) != len(items):
        raise ValueError("population drift")
    for row, (info, _, _, _) in zip(rows, items, strict=True):
        if row["id"] != info["id"]:
            raise ValueError("order drift")
        row.update({k: v for k, v in info.items() if k not in ("source", "calls")})
    save(
        path,
        dict(
            method=method,
            rows=rows,
            counts=Counter(r["status"] for r in rows),
            gated=sum(r.get("certified", False) for r in rows) if method in METHODS[:2] else None,
        ),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("method", choices=METHODS)
    p.add_argument("split", choices=["all", *map(str, range(len(PINS)))])
    p.add_argument("--worker", action="store_true")
    args = p.parse_args()
    OUT.mkdir(exist_ok=True, parents=True)
    path = OUT / f"{args.method}-{args.split}.json"
    if args.worker:
        worker(args.method, args.split, path)
    else:
        list(subjects(args.split))
        stats = measure(
            args.method,
            [sys.executable, "-m", "pythonlean.blind", args.method, args.split, "--worker"],
        )
        data = json.loads(path.read_text())
        print(stats, data["counts"], data["gated"])
        save(path, dict(**data, **stats))
