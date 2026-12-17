"""Audit denominator identity and join two different endpoints on the very same calls."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from . import ROOT
from .compet_contracts import definition, sample
from .competitors import Fn, IsolateError, SHOW, Translator, arg, isolated, py_type
from .corpus import OUT, save
from .panel import subjects


def index(rows, ids):
    by_id = {r["id"]: r for r in rows}
    if len(rows) != len(by_id) or set(by_id) != set(ids):
        raise ValueError("duplicate, missing or unexpected subjects")
    return by_id


def eligible(row, fn, record, folder):
    """Reconstruct typed Leanfran probe IDs without invoking the subject body."""
    key = row["id"]
    if record["status"] != "elaborated":
        return set()
    f = Fn(isolated(definition(row, fn), folder / (key + ".py")), key)
    digest = sha256(Translator([f]).definition(f).encode()).hexdigest()
    if digest != record["sha256"]:
        raise ValueError(f"{key}: regenerated definition differs")
    calls = set()
    if f.ret in SHOW and f.positional:
        types = [py_type(t, f.fn) for _, t in f.params]
        for i, xs in enumerate(row["calls"]):
            if len(xs) != len(types):
                continue
            try:
                for value, ty in zip(xs, types, strict=True):
                    arg(value, ty)
            except IsolateError:
                continue
            calls.add(f"{key}.{i}")
    if len(calls) != record["typed"] or not calls.issuperset(record.get("differences", {})):
        raise ValueError(f"{key}: incompatible probes")
    if "replay" in record:
        return set()
    if record.get("matched", 0) + len(record.get("differences", {})) != len(calls):
        raise ValueError(f"{key}: incomplete replay accounting")
    return calls


def audit(base, split, arm):
    data = {r["id"]: (r, f) for r, _, _, f in subjects(split)}
    probes = {key: len(row["calls"]) for key, (row, _) in data.items()}
    ctrls = base / "competitors"
    reports = {}
    result = {"split": split, "routines": len(data), "calls": sum(probes.values())}
    for method in ("leanfran", "pasta"):
        report = json.loads((ctrls / f"{method}-{split}.json").read_text())
        reports[method] = records = index(report["rows"], data)
        if report["counts"] != Counter(r["status"] for r in records.values()):
            raise ValueError(f"inconsistent totals for {method}")
        if any(r["cases"] != probes[key] for key, r in records.items()):
            raise ValueError("inconsistent calls")
    controls = {key: sha256(src.encode()).hexdigest() for key, src in sample(split)}
    for method in ("esbmc", "nagini"):
        path = ctrls / f"{method}-{split}.json"
        if not path.exists():
            result[method] = "missing report"
            continue
        report = json.loads(path.read_text())
        records = index(report["rows"], controls)
        if any(r["sha256"] != controls[key] for key, r in records.items()):
            raise ValueError(f"inconsistent {method} sources")
        if report["counts"] != Counter(r["status"] for r in records.values()):
            raise ValueError(f"inconsistent totals for {method}")
        result[method] = report["counts"]
    transfer = json.loads((base / "transfer" / f"{arm}-{split}.json").read_text())
    rows = index(transfer["rows"], data)
    failures = {r["probe"] for r in transfer["witnesses"]}
    overlap = Counter()
    paired = {}
    with TemporaryDirectory() as tmp:
        for key, (row, f) in data.items():
            other, ours = reports["leanfran"][key], rows[key]
            if ours["n"] != probes[key] or ours["project"] != row["project"]:
                raise ValueError(f"{key}: wrong split")
            leanfran = other["status"] == "elaborated"
            accepted = "reject" not in ours
            label = (
                ("both" if accepted else "leanfran_only")
                if leanfran
                else ("transfer_only" if accepted else "neither")
            )
            overlap[label] += 1
            tested = eligible(row, f, other, Path(tmp))
            if not accepted:
                continue
            for k in sorted(tested.intersection(ours["cases"])):
                paired[k] = {
                    "leanfran_return_or_error": k not in other["differences"],
                    "transfer_return_or_error_and_state": k not in failures,
                }
    return dict(result, arm=arm, declarations=overlap, common_probes=paired)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=ROOT / "artifacts")
    parser.add_argument("--arm", choices=["extended", "legacy"], default="extended")
    args = parser.parse_args()
    rows = [audit(args.base, split, args.arm) for split in ("dev", "eval", "humaneval")]
    save(OUT / "competitors" / f"overlap-{args.arm}.json", rows)
    for row in rows:
        print(row["split"], row["declarations"], len(row["common_probes"]), "common calls")


if __name__ == "__main__":
    main()
