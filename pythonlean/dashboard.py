"""Pack committed evidence for offline viewing and GitHub Pages."""

import argparse
import json
from . import ROOT


def read(file):
    return json.loads((ROOT / "artifacts" / file).read_text())


def build():
    data = {"rows": [], "timing": {}}
    for d in ("dev", "heldout"):
        frozen = read(f"frozen/{d}/report.json")
        controls = read(f"frozen/{d}/controls.json")
        after = read(f"regression/{d}.json")
        for a, b, c in zip(frozen["rows"], after["rows"], controls["rows"], strict=True):
            if a["id"] != b["id"] or a["id"] != c["id"]:
                raise ValueError("misaligned rows")
            data["rows"].append(
                dict(
                    id=a["id"],
                    name=a["name"],
                    file=a["file"],
                    group=d,
                    total=a["cases"],
                    matches=[a["matched"], b["matched"]],
                    reason=a.get("reason"),
                    lf=c["leanfran_elab"],
                    pasta=c["pasta_ir"],
                    differences=[w for w in frozen["witnesses"] if w["id"] == a["id"]],
                )
            )
        data["timing"].update(read(f"frozen/{d}_timing.json")["stages"])
    for f in ["controls_timing", "schedules_timing", "cold"]:
        data["timing"].update(read(f + ".json")["stages"])
    data["timing"].update({k + "_replay": v for k, v in read("regression/timing.json").items()})
    data["saga"] = [read(f"{d}/report.json")["exact"]["counts"] for d in ("base", "pr75")]
    return "window.report=" + json.dumps(data, ensure_ascii=True, separators=(",", ":")) + ";\n"


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    p = ROOT / "site/data.js"
    code = build()
    if ap.parse_args().check:
        if code != p.read_text():
            raise SystemExit("stale dashboard")
    else:
        p.write_text(code)
