"""Build the standalone evidence browser from audited records."""

import json
import sys
from . import ROOT


def load(name):
    return json.loads((ROOT / "artifacts" / (name + ".json")).read_text())


def build():
    data = {"paired": load("paired-balanced")["runs"]}
    sweep = load("sweep")
    data["repaired"] = sweep["repaired"]
    data["replayed"] = sweep["rerun"]
    data["controls"] = sweep["directed"]
    for split in ("dev", "eval", "humaneval"):
        name = "transfer/extended-" + split
        ext = load(name)
        old = load("transfer/legacy-" + split)
        controls = [
            load(f"competitors/actions/{p}-{split}") for p in ("leanfran", "pasta", "py2lean")
        ]
        lookups = [{x["id"]: x for x in m["rows"]} for m in [old, *controls]]
        rows = []
        for x in ext["rows"]:
            k = x["id"]
            y, leanfran, p, backend = [m[k] for m in lookups]
            rows.append(
                [
                    k,
                    x["project"],
                    x["name"],
                    x.get("reject", ""),
                    x["n"],
                    x.get("run", 0),
                    x.get("matched", 0),
                    int("reject" not in y),
                    int(leanfran["status"] == "elaborated"),
                    int(p["status"] == "named IR"),
                    backend["status"],
                    int(x.get("emitted", False)),
                ]
            )
        data[split] = dict(
            rows=rows,
            metrics=ext["metrics"],
            time=load(name + ".time"),
            legacy=old["metrics"],
            witnesses=ext["witnesses"],
        )
    other = load("dags/nested")
    data["suite"] = {
        k.removesuffix("Scheduler"): [
            x["profiles"][pr].get("valid", 0) for pr in ("plain", "release", "pinned", "resume")
        ]
        for k, x in {**load("dags/suite")["schedulers"], **other["deterministic"]}.items()
    }
    data["samples"] = {
        k.removesuffix("Scheduler"): [v["default"]["valid"], v["finite"]["valid"]]
        for k, v in other["stochastic"].items()
    }
    d = load("dags/pr75-diamond")
    data["trace"] = [d["run"]["independent"]["schedule"], d["alternative"]]
    data["graph"] = [load("dags/" + p)["counts"] for p in ("base", "pr75")]
    assert len(data["suite"]) == 34 and len(data["samples"]) == 5
    return "window.study=" + json.dumps(data, separators=(",", ":"), ensure_ascii=False) + ";\n"


if __name__ == "__main__":
    path = ROOT / "site" / "study.js"
    src = build()
    if sys.argv[1:] == ["--check"]:
        if path.read_text() != src:
            raise ValueError("Regenerate site/study.js")
    else:
        path.write_text(src)
