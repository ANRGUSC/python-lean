"""Directed replay for every formerly unprobed evaluation certificate and all changed terms."""

import argparse
import json
from .refine import Current, Refined, HEADER, typed_observation
from .transfer import ARCHIVE, DEST, check_batch, ls, val, load_definition, subjects
from .corpus import save

EXTRA = {
    "e0069": [[n] for n in (0, 1, 2, 3, 5, 8, 10, 14, 19, 24, 30, 64)],
    "e0077": [
        [15463, 23489],
        [3, 9],
        [101, 25],
        [157, 998],
        [0, 9],
        [12456, 891],
        [111111, 33333],
        [123456789, 987654321],
    ],
    "e0198": [
        [0.5, 2, 2],
        [0.2, 5, 5],
        [0.0, 2, 3],
        [0.25, -1, 4],
        [0.25, -1, 5],
        [0.375, 3.75, 8],
    ],
}


def compare():
    keys, codes, probes, changed = [], [], {}, []
    for split in ("dev", "eval", "humaneval"):
        prior = json.loads((ARCHIVE / f"extended-{split}.json").read_text())
        budget = {w["probe"].split(".")[0] for w in prior["witnesses"] if "!iteration" in w["lean"]}
        for (row, _, tree, fn), rec in zip(subjects(split), prior["rows"], strict=True):
            k = row["id"]
            if k != rec["id"]:
                raise ValueError("subject drift")
            if "reject" in rec:
                continue
            if split == "eval" and bool(rec.get("run", 0)) == (k in EXTRA):
                raise ValueError("supplement must cover every unprobed evaluation certificate")
            limit = 16384 if k in budget else 1024
            left, right = Refined(tree, fn, limit), Current(tree, fn, limit)
            old, new = left.generate(k), right.generate(k)
            if old != new:
                changed.append(k)
            elif k not in EXTRA:
                continue
            calls = EXTRA.get(k, row["calls"])
            py = load_definition(tree, fn, right)
            for label in ("before", "after"):
                name = label + k
                keys.append(name)
                # Generate afresh to avoid rewriting constants or local identifiers.
                compiler = Refined if label == "before" else Current
                codes.append(compiler(tree, fn, limit).generate(name))
                for j, args in enumerate(calls):
                    key = k + "." + str(j)
                    if k not in EXTRA and key not in rec["cases"]:
                        continue
                    if key not in probes:
                        probes[key] = dict(
                            args=args, expected=typed_observation(py, args), extra=k in EXTRA
                        )
                    codes.append(
                        f'#eval IO.println ("@{label}{key} " ++ displayCells (target {name} 128 {ls(map(val, args))}))\n'
                    )
    DEST.mkdir(parents=True, exist_ok=True)
    out, digest = check_batch(codes, HEADER, DEST / "supplement.lean", keys)
    for key, row in probes.items():
        for label in ("before", "after"):
            row[label] = out.pop(label + key)
        if "!" in row["after"] or row["expected"] != row["after"]:
            raise ValueError((key, row))
    if out:
        raise ValueError("unexpected observations")
    return dict(changed=changed, sha256=digest, observations=probes)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    data = compare()
    dest = ARCHIVE.parent / "supplement.json"
    if p.parse_args().check:
        if json.loads(dest.read_text()) != data:
            raise ValueError("supplement drift")
    else:
        save(dest, data)
    rows = list(data["observations"].values())
    print(
        len(data["changed"]),
        "changed declarations,",
        len(rows),
        "checks,",
        sum(r["extra"] for r in rows),
        "directed,",
        sum(r["expected"] != r["before"] for r in rows),
        "repaired",
    )
