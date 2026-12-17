"""Materialize just the pinned repositories the baseline runners read."""

import subprocess

from .panel import PINS
from .sources import DEPS, LOCK


def prepare():
    for repo, folder, rev in (
        ("TheAlgorithms/Python", "algorithms", PINS["algorithms"]),
        ("openai/human-eval", "human-eval", PINS["humaneval"]),
        ("siddhartha-gadgil/PastaLean", "PastaLean", LOCK["siddhartha-gadgil/PastaLean"]),
        ("conao3/lean-leanfran", "lean-leanfran", LOCK["conao3/lean-leanfran"]),
    ):
        path = DEPS / folder
        if not path.exists():
            subprocess.run(["git", "init", "-q", str(path)], check=True)
            subprocess.run(
                ["git", "fetch", "--depth=1", f"https://github.com/{repo}.git", rev],
                check=True,
                cwd=path,
            )
            subprocess.run(["git", "checkout", "--detach", rev], check=True, cwd=path)
        if (
            subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
            != rev
        ):
            raise ValueError(f"Wrong checkout for {folder}, expected {rev}")
        subprocess.run(["git", "diff", "--exit-code", rev], check=True, cwd=path)


if __name__ == "__main__":
    prepare()
