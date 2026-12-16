"""Run measured groups without conflating metric categories."""

import argparse
import json
import platform
from .bench import measure
from .corpus import OUT, save


def experiment(group):
    cmds = {
        "schedules": {"schedules": ["make", "schedules"]},
        "controls": {
            "direct": ["python", "-m", "pythonlean.baselines", "direct"],
            "nagini": ["python", "-m", "pythonlean.baselines", "nagini"],
        },
    }
    for d in ("dev", "heldout"):
        cmds[d] = {
            d: ["python", "-m", "pythonlean.corpus", d],
            d + "_controls": ["python", "-m", "pythonlean.baselines", d],
        }
    data = {"python": platform.python_version(), "machine": platform.machine(), "stages": {}}
    for k, cmd in cmds[group].items():
        data["stages"][k] = measure(k, cmd)
        save(OUT / (group + "_timing.json"), data)
    print(json.dumps(data))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("group", choices=["dev", "heldout", "controls", "schedules"])
    experiment(p.parse_args().group)
