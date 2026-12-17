"""Pair frozen declaration rows across tools without selecting successful subsets."""

from collections import Counter
import argparse
from hashlib import sha256
import gzip
import json
from pathlib import Path
from . import ROOT
from .blind import PINS
from .corpus import save

ARCHIVE = ROOT / "artifacts/blind"
METHODS = ["current", "packages", "leanfran", "py2lean"]


def merge(parts):
    rows = {}
    costs = {}
    for method in METHODS:
        timings = []
        data = []
        for split in range(len(PINS)) if method == "py2lean" else ["all"]:
            part = parts[f"{method}-{split}"]
            if (
                part["method"] != method
                or Counter(x["status"] for x in part["rows"]) != part["counts"]
            ):
                raise ValueError("bad report")
            if method == "py2lean" and {x["project"] for x in part["rows"]} != {list(PINS)[split]}:
                raise ValueError("wrong shard")
            timings.append([part["seconds"], part["peak_rss_mib"]])
            data.extend(part["rows"])
        if len(data) != 816 or len({r["id"] for r in data}) != 816:
            raise ValueError("denominator drift")
        rows[method] = data
        costs[method] = [round(sum(x for x, y in timings), 3), max(y for x, y in timings)]
    projects = {name: Counter() for name in PINS}
    combined = []
    for col in zip(*rows.values(), strict=True):
        r = col[0]
        if any(
            len({x[k] for x in col}) != 1
            for k in ["file", "name", "line", "digest", "id", "project", "scope"]
        ):
            raise ValueError("source mismatch")
        counts = projects[r["project"]]
        counts["n"] += 1
        successful = []
        for m, v in zip(METHODS, col, strict=True):
            ok = v["status"] == "elaborated"
            counts[m] += int(ok)
            counts[m + "_tool_errors"] += int(v["status"] == "tool error")
            if v.get("certified"):
                if not ok:
                    raise ValueError("inconsistent gate")
                counts[m + "_gate"] += 1
            if ok:
                successful.append(m)
        counts["both"] += int("py2lean" in successful and "packages" in successful)
        for m in METHODS[:2]:
            counts[m + "_gate"] += 0
        combined.append((r["id"], successful))
    total = Counter()
    for group in projects.values():
        total.update(group)
    summary = dict(
        projects=projects,
        total=total,
        costs=costs,
        pairs=sha256(json.dumps(combined).encode()).hexdigest(),
    )
    return summary


def dashboard(summary):
    def stats(name):
        return json.loads((ROOT / "artifacts/ledger" / (name + ".json")).read_text())["stats"]

    bounds = stats("bounds")
    grid = {}
    for name, obs in stats("counts").items():
        plan = bounds.get(name, {})
        if sum(plan.values()) != obs.get("valid", 0):
            raise ValueError("schedule counts disagree")
        grid[name] = {**plan, **obs}
    data = dict(study=summary, grid=grid)
    return "window.packageStudy = " + json.dumps(data, sort_keys=True, indent=2) + ";\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path)
    args = p.parse_args()
    path = ARCHIVE / "workers.json.gz"
    site = ROOT / "site/repositories.js"
    if args.archive:
        parts = {f.stem: json.loads(f.read_text()) for f in args.archive.glob("*.json")}
        output = merge(parts)
        ARCHIVE.mkdir(parents=True, exist_ok=True)
        path.write_bytes(
            gzip.compress(
                json.dumps(parts, sort_keys=True, separators=(",", ":")).encode(), mtime=0
            )
        )
        save(ARCHIVE / "summary.json", output)
        site.write_text(dashboard(output))
    else:
        output = merge(json.loads(gzip.decompress(path.read_bytes())))
        if site.read_text() != dashboard(output):
            raise ValueError("dashboard drift")
        if output != json.loads((ARCHIVE / "summary.json").read_text()):
            raise ValueError("frozen results drift")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
