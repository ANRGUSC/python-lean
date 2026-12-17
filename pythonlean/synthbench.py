"""Measure regeneration and independent Lean re-elaboration. Requires built PyLean.Runtime."""

import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

from .bench import measure


def main():
    metrics = {
        "platform": [platform.system(), platform.machine()],
        "python": platform.python_version(),
        "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
        "z3": subprocess.check_output(["z3", "-version"], text=True).strip(),
        "inference_tokens": 0,
        "inference_cost_usd": 0,
        "authoring_tokens": None,
        "authoring_cost_usd": None,
        "manual_edits_during_execution": 0,
        "stages": {},
    }
    stages = metrics["stages"]
    stages["synthesis_and_replay"] = measure(
        "search", [sys.executable, "-m", "pythonlean.synth", "--check"]
    )
    with TemporaryDirectory() as tmp:
        Path(tmp, "PyLean").mkdir()
        # Lean selects a single search root for a namespace. Supply only the built
        # dependencies, excluding stale synthesis objects, under the private root.
        for dep in Path(".lake/build/lib/lean/PyLean").glob("*.olean*"):
            if not dep.name.startswith("Synth"):
                Path(tmp, "PyLean", dep.name).symlink_to(dep.resolve())
        os.environ["LEAN_PATH"] = tmp
        for mod in ("Synth", "SynthPower"):
            stages[mod] = measure(
                mod,
                [
                    "lean",
                    "-j1",
                    "-o",
                    f"{tmp}/PyLean/{mod}.olean",
                    f"PyLean/{mod}.lean",
                ],
            )
        path = Path("results/synth_timing.json")
        path.parent.mkdir(exist_ok=True)
        metrics["wrong_xor_coefficient_rejected"] = None
        path.write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n")
        # Mutate only the polynomial at the generated theorem, retaining the expected
        # XOR specification and original program. Check that the kernel route rejects it.
        src = Path("PyLean/Synth.lean").read_text()
        pattern = "(-2) * (bit x) * (bit y)"
        if src.count(pattern) != 1:
            raise ValueError("XOR witness changed")
        probe = Path(tmp, "Negative.lean")
        body = src[src.index("theorem p046_polynomial") : src.index("def p049 :")]
        body = body.replace("p046_polynomial", "bad_poly").replace("p046_spec", "bad_goal")
        probe.write_text(
            "import PyLean.Synth\nopen PyLean.Machine PyLean.Py PyLean.Synth\n"
            + body.replace(pattern, "(-1) * (bit x) * (bit y)")
        )
        run = subprocess.run(
            ["lean", "-j1", str(probe)], capture_output=True, text=True, timeout=240
        )
        if run.returncode == 0 or "rfl" not in run.stdout or "error" not in run.stdout:
            raise RuntimeError(run.stdout + run.stderr)
        metrics["wrong_xor_coefficient_rejected"] = True
    path.write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n")
    print(path.read_text())


if __name__ == "__main__":
    main()
