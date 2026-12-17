"""Remove a single extension on the development population, leaving the other gates intact."""

import argparse
import json
from .extended import WATCH, Extended
from .transfer import ARCHIVE, load_definition, Unsupported
from .panel import subjects
from .corpus import save


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    records = json.loads((ARCHIVE / "extended-dev.json").read_text())["rows"]
    accepted = {r["id"] for r in records if "reject" not in r}
    loss = {k: [] for k in sorted(WATCH)}
    for r, _, m, f in subjects("dev"):
        key = r["id"]
        if key not in accepted:
            continue
        for k in loss:
            try:
                c = Extended(m, f, disabled=[k])
                c.generate(key)
                load_definition(m, f, c)
            except Unsupported:
                loss[k].append(key)
    report = {
        "scope": "development only, emitted program and input gates, no new proof checks",
        "baseline": len(accepted),
        "lost": loss,
    }
    path = ARCHIVE.parent / "ablation.json"
    if args.check:
        if report != json.loads(path.read_text()):
            raise ValueError("ablation drift")
    else:
        save(path, report)
    print({k: len(v) for k, v in loss.items()})


if __name__ == "__main__":
    main()
