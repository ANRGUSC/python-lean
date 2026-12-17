"""Replay the post-evaluation whole-module scan with an exact per-definition check."""

import gzip
from pathlib import Path
import tempfile
import json
from . import ROOT
from .blind import PINS, checkout
from .verify import run


def coverage(data):
    return [
        (r["file"], r["line"], r["function"], r["file_sha256"], r["exact"], r["command"])
        for r in data["rows"]
    ]


def main():
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        for repo in PINS:
            for path, raw in checkout(repo):
                file = root / repo / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(raw)
        report = run(root, ROOT / "results/scan")
    frozen = json.loads(gzip.decompress((ROOT / "artifacts/blind/inventory.json.gz").read_bytes()))
    if report["unreadable"] or coverage(report) != coverage(frozen):
        raise ValueError("module inventory drift")
    print(report["definitions"], report["source_checked"], report["command_checked"])


if __name__ == "__main__":
    main()
