"""Require the exact checked-in evidence, except for elapsed time and RSS."""

import json
from .corpus import ROOT, OUT

ART = ROOT / "artifacts"


def stable(path):
    def clean(d):
        return {k: v for k, v in d.items() if not k.endswith("_ms") and k != "seconds"}

    return json.loads(path.read_text(), object_hook=clean)


def check(a, b):
    if stable(a) != stable(b):
        raise SystemExit(f"Evidence drift between {a} and {b}")


def main():
    for d in ("dev", "heldout"):
        check(OUT / d / "report.json", ART / "regression" / (d + ".json"))
        check(OUT / d / "controls.json", ART / "frozen" / d / "controls.json")
        expected = (
            ART / "regression/Heldout.lean"
            if d == "heldout"
            else ART / "frozen/dev/Certificates.lean"
        )
        if (OUT / d / "Certificates.lean").read_bytes() != expected.read_bytes():
            raise SystemExit("Certificate drift for " + d)
    for control in ("direct", "nagini"):
        check(OUT / control / "report.json", ART / "controls" / (control + ".json"))
    print("All corpus results and comparison outcomes match.")


if __name__ == "__main__":
    main()
