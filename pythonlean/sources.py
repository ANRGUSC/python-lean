"""Resolve all pins without pulling SAGA's unrelated optional schedulers."""

from hashlib import sha256
import json
import subprocess
from urllib.request import urlopen
from . import ROOT, DEPS

LOCK = json.loads((ROOT / "sources.json").read_text())
SAGA = DEPS / "saga"


def check_source(root=SAGA):
    for name, digest in LOCK["sha256"].items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unreviewed SAGA source: {name}")


def bootstrap():
    DEPS.mkdir(exist_ok=True)
    for key, version in LOCK.items():
        if key == "sha256":
            continue
        dest = DEPS / key.split("/")[1]
        if key == "ANRGUSC/saga":
            for name, digest in LOCK["sha256"].items():
                path = SAGA / name
                path.parent.mkdir(exist_ok=True, parents=True)
                with urlopen(
                    f"https://raw.githubusercontent.com/{key}/{version}/src/{name}", timeout=60
                ) as response:
                    data = response.read()
                if sha256(data).hexdigest() != digest:
                    raise ValueError(f"Source mismatch: {name}")
                path.write_bytes(data)
            continue
        git = ["git", "-C", str(dest)]
        if not dest.exists():
            subprocess.run(["git", "init", "-q", str(dest)], check=True)
        subprocess.run(
            [*git, "fetch", "-q", "--depth=1", f"https://github.com/{key}.git", version], check=True
        )
        subprocess.run([*git, "checkout", "-q", "--detach", version], check=True)
        subprocess.run([*git, "diff", "--exit-code", version], check=True)
    check_source()


if __name__ == "__main__":
    bootstrap()
