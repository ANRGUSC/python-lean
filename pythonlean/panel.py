"""File-disjoint, precommitted trials. No code from the sources runs on import."""

import ast
import doctest
from functools import lru_cache
import gzip
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import sysconfig
from . import ROOT, DEPS

HERE = ROOT / "benchmark/panel"
PINS = {
    "algorithms": "9059f70e80e3be3c987b9e7c20d63f5053b0d440",
    "networkx": "3.7",
    "numpy": "2.3.5",
    "pydantic": "2.13.4",
    "humaneval": "b9453e8f1865df0a0057a1383767caa400acfbcf",
}
QUOTAS = {"algorithms": (620, 1), "networkx": (140, 3), "numpy": (130, 6), "pydantic": (110, 5)}
OMIT = set(
    "tests test benchmarks testing _vendor vendor testdata ciphers blockchain hashes web_programming networking_flow scripts project_euler file_transfer".split()
)


def digest(data):
    return sha256(data).hexdigest()


def root(name):
    if name == "algorithms":
        return DEPS / name
    if name == "humaneval":
        return DEPS / "human-eval/data/HumanEval.jsonl.gz"
    if version(name) != PINS[name]:
        raise ValueError(name)
    return Path(sysconfig.get_path("purelib")) / name


def literal_calls(f, extra=None):
    args = f.args.posonlyargs + f.args.args
    try:
        examples = doctest.DocTestParser().get_examples(ast.get_docstring(f) or "")
    except ValueError:
        examples = []
    pool = []
    for ex in examples:
        try:
            pool.append(ast.parse(ex.source.strip(), mode="eval").body)
        except SyntaxError:
            pass
    if extra:
        pool.extend(c for c in ast.walk(ast.parse(extra)) if isinstance(c, ast.Call))
    out = []
    for c in pool:
        if not (
            isinstance(c, ast.Call)
            and isinstance(c.func, ast.Name)
            and c.func.id in (f.name, "candidate")
            and not c.keywords
            and len(c.args) == len(args)
        ):
            continue
        try:
            xs = [ast.literal_eval(x) for x in c.args]
            if len(repr(xs)) > 200 or json.loads(json.dumps(xs, allow_nan=False)) != xs:
                continue
            if repr(xs) not in [repr(v) for v in out]:
                out.append(xs)
        except (TypeError, ValueError, SyntaxError):
            continue
    return out[:8]


@lru_cache
def human():
    with gzip.open(root("humaneval"), "rt") as fh:
        return [json.loads(s) for s in fh]


def parsed(project, key):
    path = root(project)
    if project == "humaneval":
        item = human()[int(key)]
        data = (item["prompt"] + item["canonical_solution"]).encode()
        extra = item["test"]
    else:
        path = path / key
        data = path.read_bytes()
        extra = None
    return path, data, ast.parse(data), extra


def subjects(split):
    data = (HERE / (split + ".json")).read_bytes()
    lock = json.loads((HERE / "lock.json").read_text())
    if digest(data) != lock[split] or lock["pins"] != PINS:
        raise ValueError("manifest drift")
    for i, (project, key, name, line, checksum) in enumerate(json.loads(data)):
        path, data, tree, extra = parsed(project, key)
        if digest(data) != checksum:
            raise ValueError(f"{project}/{key} changed")
        f = next(
            f
            for f in tree.body
            if isinstance(f, ast.FunctionDef) and f.name == name and f.lineno == line
        )
        row = dict(
            id=split[0] + f"{i:04d}",
            file=key,
            project=project,
            name=name,
            types=[
                ast.unparse(a.annotation) if a.annotation else ""
                for a in f.args.posonlyargs + f.args.args
            ],
            source=data.decode(),
            calls=literal_calls(f, extra),
        )
        yield row, path, tree, f


def freeze():
    old = {
        r["file"] for r in json.loads((ROOT / "benchmark/manifest.json").read_text())["routines"]
    }
    buckets = {"dev": [], "eval": [], "humaneval": []}
    seen = set()

    def order(k):
        return digest(("PL-2026-12-17-v1/" + str(k)).encode())

    for project, (quota, cap) in QUOTAS.items():
        files = sorted(
            (
                str(f.relative_to(root(project)))
                for f in root(project).rglob("*.py")
                if not set(f.parts).intersection(OMIT) and not f.name.startswith("test")
            ),
            key=order,
        )
        for split, n in (("eval", quota // 5), ("dev", 4 * quota // 5)):
            while n:
                key = files.pop()
                if project == "algorithms" and key in old:
                    continue
                try:
                    _, data, tree, _ = parsed(project, key)
                except SyntaxError:  # Python 3.13 only
                    continue
                funcs = [
                    x
                    for x in tree.body
                    if isinstance(x, ast.FunctionDef)
                    and x.args.args
                    and not x.name.startswith(("_", "test", "main"))
                ]
                used = 0
                for f in sorted(funcs, key=lambda x: order(x.name)):
                    body = f.body[1:] if ast.get_docstring(f) is not None else f.body
                    sig = ast.dump(ast.Module(body=body, type_ignores=[]))
                    if sig in seen or not body:
                        continue
                    seen.add(sig)
                    buckets[split].append((project, key, f.name, f.lineno, digest(data)))
                    n -= 1
                    used += 1
                    if used == cap or not n:
                        break
    for i, item in enumerate(human()):
        _, data, tree, _ = parsed("humaneval", str(i))
        f = next(
            x for x in tree.body if isinstance(x, ast.FunctionDef) and x.name == item["entry_point"]
        )
        buckets["humaneval"].append(("humaneval", str(i), f.name, f.lineno, digest(data)))
    assert [len(v) for v in buckets.values()] == [800, 200, 164]
    return {
        k: (json.dumps(sorted(rows, key=order), separators=(",", ":")) + "\n").encode()
        for k, rows in buckets.items()
    }


if __name__ == "__main__":
    import sys

    tables = freeze()
    tables["lock"] = (
        json.dumps(
            {"pins": PINS, **{k: digest(v) for k, v in tables.items()}}, sort_keys=True, indent=2
        )
        + "\n"
    ).encode()
    for k, data in tables.items():
        dest = HERE / (k + ".json")
        if sys.argv[1:] == ["--create"]:
            dest.open("xb").write(data)
        elif dest.read_bytes() != data:
            raise ValueError(k)
