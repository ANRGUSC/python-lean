"""Post-hoc comparison at the weaker, common definition-elaboration endpoint."""

import argparse
from collections import Counter
import json

from . import ROOT
from .compiler import Unsupported
from .corpus import save
from .extended import Extended, PREAMBLE
from .panel import subjects
from .transfer import ARCHIVE, DEST, check_batch

PATH = ROOT / "artifacts/elaboration.json"


def compare(split):
    def read(base, stem):
        return json.loads((base / f"{stem}-{split}.json").read_text())["rows"]

    baseline = ROOT / "artifacts/competitors/actions"
    locked = read(ARCHIVE, "extended")
    pasta = read(baseline, "py2lean")
    leanfran = read(baseline, "leanfran")
    keys, codes, rows = [], [], []
    for (r, _, tree, f), old, py, lf in zip(subjects(split), locked, pasta, leanfran, strict=True):
        k = r["id"]
        if not k == old["id"] == py["id"] == lf["id"]:
            raise ValueError("row drift")
        try:
            src = Extended(tree, f).generate(k)
        except Unsupported:
            emitted = False
        else:
            keys.append(k)
            codes.append(src)
            emitted = True
        if emitted != old.get("emitted", False):
            raise ValueError("emission drift at " + k)
        rows.append(
            dict(
                id=k,
                transfer=emitted,
                certified="reject" not in old,
                pasta=py["status"] == "elaborated",
                leanfran=lf["status"] == "elaborated",
            )
        )
    # A failed batch aborts the report. A generated string alone earns no credit.
    DEST.mkdir(exist_ok=True, parents=True)
    responses, digest = check_batch(codes, PREAMBLE, DEST / ("all-" + split + ".lean"), keys)
    if responses:
        raise ValueError("unexpected observations")
    counts = {}
    for tool in ("pasta", "leanfran"):
        for a in ("transfer", "certified"):
            counts[a + "_vs_" + tool] = dict(
                Counter(
                    ("both" if x[tool] else "transfer_only")
                    if x[a]
                    else ("other_only" if x[tool] else "neither")
                    for x in rows
                )
            )
    return dict(digest=digest, total=len(rows), elaborated=len(keys), counts=counts, rows=rows)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    outcome = {}
    for split in ("dev", "eval", "humaneval"):
        outcome[split] = compare(split)
        print(split, outcome[split]["elaborated"], outcome[split]["counts"], flush=True)
    save(DEST / PATH.name, outcome)
    if args.check:
        if outcome != json.loads(PATH.read_text()):
            raise SystemExit("elaboration drift")
    else:
        save(PATH, outcome)
