"""Exact certificates for concrete SAGA schedules. No rounding of observed times."""

from dataclasses import asdict, replace
from pathlib import Path
import json
from .dags_suite import cases, load, exercise
from .dags_nested import nested, stochastic, sample

DEST = Path("results/ledger")


def collect():
    lib = load(Path(".deps/dag-saga"))
    for family in (lib, nested(lib)):
        for name in family.__all__:
            for group, j in cases():
                r, _ = exercise(family, name, j, None)
                yield [name, group, asdict(j), r["python"], r["issues"]]
    for name, make in stochastic(lib).items():
        for group, j in cases():
            if group != "plain":
                continue
            for local in (False, True):
                for seed in (0, 1):
                    trial = replace(j, finite_local=local)
                    r = sample(make, trial, seed)
                    job = asdict(trial)
                    if "cost" in r:
                        job["cost"] = r["cost"]
                    yield [name, f"local={local},seed={seed}", job, r, r["issues"]]


def capture():
    DEST.mkdir(exist_ok=True, parents=True)
    with (DEST / "raw.jsonl").open("w") as f:
        for row in collect():
            print(json.dumps(row, sort_keys=True, separators=(",", ":")), file=f, flush=True)


def number(x):
    if type(x) not in (int, float) or x < 0 or int(x) != x:
        raise ValueError("not a natural tick")
    return int(x)


def render(job, rows):
    if sorted(number(r["node"]) for r in rows) != list(range(len(job["speed"]))):
        raise ValueError("processor domain")
    costs = list(map(number, job["cost"]))
    speeds = list(map(number, job["speed"]))
    if not all(costs + speeds):
        raise ValueError("positive time model")
    eligible = [
        [p for p in range(len(speeds)) if not job["masks"] or number(job["masks"][i]) & (1 << p)]
        for i in range(len(costs))
    ]
    edges = [tuple(map(number, e)) for e in job["edges"]]
    if any(len(e) != 3 or max(e[:2]) >= len(costs) for e in edges):
        raise ValueError("edge domain")
    if any(type(job[k]) is not bool for k in ("prefix", "finite_local")):
        raise ValueError("invalid mode")
    mode = str(job["prefix"]).lower() + ", " + str(job["finite_local"]).lower()
    problem = f"⟨{costs}, {speeds}, {eligible}, {edges}, {number(job['now'])}, {mode}⟩"
    entries = []
    for r in rows:
        for t in r["tasks"]:
            data = [number(x) for x in (t["task"], r["node"], t["start"], t["stop"])]
            entries.append("⟨" + ", ".join(map(str, data)) + "⟩")
    return problem, "[" + ", ".join(entries) + "]"


def certify(raw):
    from collections import Counter, defaultdict
    from hashlib import sha256
    from .bench import measure
    from .corpus import save

    stats = defaultdict(Counter)
    rows = [json.loads(line) for line in raw.splitlines()]
    if len(rows) != 4056 or len({r[0] for r in rows}) != 39:
        raise ValueError("grid drift")
    for x in json.loads(Path("artifacts/dags/smt.json").read_text()):
        r = x["observation"]
        rows.append(["SMTScheduler", "control", r["input"], r["python"], r["issues"]])
    table, refs, defs = {}, [], []
    for name, group, j, out, issues in rows:
        if group == "control":
            name += " (finite control)"
        if "schedule" not in out or out.get("exception") is not None:
            if not issues:
                raise ValueError("unclassified failure")
            stats[name][issues[0]] += 1
            refs.append(None)
            continue
        if not set(issues) <= {
            "missing",
            "eligibility",
            "release",
            "prefix",
            "duration",
            "overlap",
            "precedence",
            "duplicate",
            "unknown",
        }:
            raise ValueError(issues)
        p, xs = render(j, out["schedule"])
        k = (p, xs)
        if k not in table:
            i = len(table)
            table[k] = i
            defs.append(f"def p{i} : Problem := {p}\ndef x{i} : List Job := {xs}\n")
            if issues:
                defs.append(
                    f"theorem case{i} : ¬Valid p{i} x{i} := fun h => Bool.noConfusion (show false = true from (reflect _ _).mpr h)\n"
                )
            else:
                defs.append(f"theorem case{i} : Valid p{i} x{i} := (reflect _ _).mp rfl\n")
        elif bool(issues) != ("¬Valid" in defs[2 * table[k] + 1]):
            raise ValueError("conflicting classifications")
        stats[name]["invalid" if issues else "valid"] += 1
        refs.append(table[k])
    if not all(sum(v.values()) == (26 if "control" in name else 104) for name, v in stats.items()):
        raise ValueError("incomplete grid")
    path = DEST / "LedgerCases.lean"
    path.write_text(
        "import PyLean.Ledger\nopen PyLean.Ledger\nset_option maxRecDepth 8192\n" + "".join(defs)
    )
    save(
        DEST / "counts.json",
        dict(
            digest=sha256(raw).hexdigest(),
            unique=len(table),
            stats=stats,
            proof_sha256=sha256(path.read_bytes()).hexdigest(),
            proof_id=refs,
        ),
    )
    save(DEST / "timing.json", measure("certificates", ["lake", "env", "lean", "-j2", str(path)]))
    print(len(table), "distinct certificates", sum(i is not None for i in refs), "returns")


if __name__ == "__main__":
    import argparse, gzip

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--live", action="store_true")
    args = p.parse_args()
    DEST.mkdir(exist_ok=True, parents=True)
    if args.live:
        capture()
        raw = (DEST / "raw.jsonl").read_bytes()
    else:
        raw = gzip.decompress(Path("artifacts/ledger/raw.jsonl.gz").read_bytes())
    certify(raw)
