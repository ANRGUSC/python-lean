"""One cold project build and measured verification stages. Acquisition excluded."""

import json
import platform
import subprocess
import sys
import time
from pathlib import Path

import psutil


def measure(stage, command):
    print(f"\n[{stage}] {' '.join(command)}", flush=True)
    start = time.monotonic()
    peak = 0
    with subprocess.Popen(command) as child:
        proc = psutil.Process(child.pid)
        while child.poll() is None:
            try:
                processes = [proc, *proc.children(recursive=True)]
            except psutil.NoSuchProcess:
                break
            rss = 0
            for p in processes:
                try:
                    rss += p.memory_info().rss
                except psutil.NoSuchProcess:
                    pass
            peak = max(peak, rss)
            time.sleep(0.01)
        child.wait()
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, command)
    return {"seconds": round(time.monotonic() - start, 3), "peak_rss_mib": round(peak / 2**20, 1)}


def main():
    out = Path("results")
    out.mkdir(exist_ok=True)
    subprocess.run(["lake", "clean"], check=True)
    stages = {
        "validate_generation": ["python", "-m", "pythonlean.generate", "--check"],
        "lean_proofs": ["lake", "build", "PyLean"],
        "lean_executable_incremental": ["lake", "build", "heft"],
        "audit": ["python", "-m", "pythonlean.audit"],
        "tests": ["python", "-m", "unittest", "discover", "-s", "tests", "-v"],
        "bounded": ["python", "-m", "pythonlean.check"],
        "replay": [
            "python",
            "-m",
            "pythonlean.check",
            "--replay",
            *map(str, sorted(Path("artifacts/traces").glob("*.json"))),
        ],
        "nagini_argmin": ["nagini", "comparison/argmin.py"],
    }
    data = {
        "system": [platform.system(), platform.machine()],
        "python": sys.version.split()[0],
        "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
        "measurement": "One run. Process tree RSS sampled every 10 ms. Shared pages may count more than once.",
        "stages": {},
    }
    for name, command in stages.items():
        data["stages"][name] = measure(name, command)
        (out / "metrics.json").write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
