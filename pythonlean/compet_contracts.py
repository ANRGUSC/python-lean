"""Independent verifier controls on a predetermined subset and annotated challenge."""

import argparse
import ast
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import signal
import subprocess
import time

import psutil

from .corpus import OUT, corpus, save
from .panel import subjects


def definition(row, fn):
    """Keep decorators and signature. Drop surrounding module, never execute it."""
    start = min([fn.lineno] + [d.lineno for d in fn.decorator_list])
    return "\n".join(row["source"].split("\n")[start - 1 : fn.end_lineno]) + "\n"


def sample(split):
    groups = defaultdict(list)
    for row, _, _, fn in subjects(split):
        ident = row["id"]
        score = sha256(("nagini-v1:" + ident).encode()).hexdigest()
        groups[row["project"]].append((score, ident, definition(row, fn)))
    for group in sorted(groups):
        for _, ident, src in sorted(groups[group])[:3]:
            yield ident, src


def annotated():
    """Pair each contract with a known-false postcondition. Same computational body."""
    for row, path, _, f in corpus("dev"):
        key = row["id"]
        if key not in {"p036", "p056"}:
            continue
        source = ast.get_source_segment(path.read_text(), f)
        start = f.body[1].lineno - f.lineno
        lines = source.split("\n")
        for mutant in (False, True):
            if key == "p036":
                contract = [
                    "    Requires(position >= 0)",
                    "    Ensures(2 * Result() == position * (position + 1)"
                    + (" + 1" if mutant else "")
                    + ")",
                ]
            else:
                limit = 0 if mutant else 1
                contract = [f"    Ensures(-1 <= Result() and Result() <= {limit})"]
            yield (
                key + ("_mutant" if mutant else "_contract"),
                "\n".join(
                    ["from nagini_contracts.contracts import Requires, Ensures, Result"]
                    + lines[:start]
                    + contract
                    + lines[start:]
                )
                + "\n",
            )


def classify(method, rc, output):
    if rc is None:
        return "timeout"
    if method == "nagini":
        if rc == 0 and "Verification successful" in output:
            return "verified"
        if "Translation failed" in output:
            return "translation failure"
        if "Verification failed" in output:
            return "unproved"
    if method == "esbmc":
        if rc == 0 and "VERIFICATION SUCCESSFUL" in output:
            return "bounded success"
        if "VERIFICATION FAILED" in output:
            return "bounded failure"
    return "tool error"


def run(command, cwd, seconds=30):
    """Limit the whole process group, including solver subprocesses."""
    start = time.monotonic()
    end = start + seconds
    peak = 0
    rc = None
    log = cwd / "process.log"
    with (
        log.open("wb") as stdout,
        subprocess.Popen(
            command,
            cwd=cwd,
            stdout=stdout,
            stderr=subprocess.STDOUT,
            start_new_session=True,
            env={**os.environ, "JAVA_TOOL_OPTIONS": "-XX:ActiveProcessorCount=2 -Xmx768m"},
        ) as child,
    ):
        root = psutil.Process(child.pid)
        try:
            while (rc := child.poll()) is None:
                if time.monotonic() >= end:
                    break
                try:
                    rss = sum(p.memory_info().rss for p in [root, *root.children(recursive=True)])
                    peak = max(peak, rss)
                except psutil.NoSuchProcess:
                    pass
                time.sleep(0.01)
        finally:
            if rc is None:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
    return (
        rc,
        log.read_text(errors="replace"),
        {"seconds": round(time.monotonic() - start, 3), "peak_rss_mib": round(peak / 2**20, 1)},
    )


def analyze(method, split):
    if method != "nagini" and split == "contracts":
        raise ValueError("Annotated controls are Nagini-specific")
    executable = shutil.which(method)
    records = []
    if split == "gcd":
        jobs = [
            (r["id"], definition({"source": path.read_text()}, f))
            for r, path, _, f in corpus("dev")
            if r["id"] == "p002"
        ]
    elif split == "contracts":
        jobs = annotated()
    else:
        jobs = sample(split)
    for ident, src in jobs:
        item = {"id": ident, "sha256": sha256(src.encode()).hexdigest()}
        records.append(item)
        if not executable:
            item["status"] = "unavailable"
            continue
        with TemporaryDirectory() as td:
            file = Path(td) / (ident + ".py")
            file.write_text(src)
            args = [executable, str(file)]
            if method == "esbmc":
                name = next(x.name for x in ast.parse(src).body if isinstance(x, ast.FunctionDef))
                args += ["--function", name, "--unwind", "16"]
            code, out, timing = run(args, Path(td))
            status = classify(method, code, out)
            print(ident, status, code, timing, flush=True)
            item.update(timing, status=status, code=code)
            lines = out.replace(td + "/", "").splitlines()
            if method == "esbmc":
                if "Violated property:" in out:
                    detail = out.split("Violated property:", 1)[1].splitlines()
                    item["property"] = next(
                        (
                            line.strip()[:160]
                            for line in detail
                            if line.strip() and not line.strip().startswith("file ")
                        ),
                        None,
                    )
                item["unwind"] = 16
            if code:
                details = [
                    s
                    for s in lines
                    if re.search(
                        "error|precondition|postcondition|not supported|unsupported|invalid program|permission",
                        s,
                        re.I,
                    )
                ]
                item["diagnostic"] = next(
                    (s for s in details if s != "Errors:"), lines[-1] if lines else "empty"
                )[:200]
    result = {
        "method": method,
        "split": split,
        "budget_seconds": 30,
        "counts": dict(Counter(r["status"] for r in records)),
        "seconds": round(sum(r.get("seconds", 0) for r in records), 3) if executable else None,
        "peak_rss_mib": max((r.get("peak_rss_mib", 0) for r in records), default=None)
        if executable
        else None,
        "rows": records,
    }
    save(OUT / "competitors" / f"{method}-{split}.json", result)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("method", choices=["nagini", "esbmc"])
    parser.add_argument("split", choices=["dev", "eval", "humaneval", "contracts", "gcd"])
    opts = parser.parse_args()
    print(analyze(opts.method, opts.split)["counts"])
