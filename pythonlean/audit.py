"""Check all public certificate dependencies against Lean's standard axioms."""

from pathlib import Path
import re
import subprocess

from . import ROOT

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit():
    sources = [ROOT / "PyLean.lean", *(ROOT / "PyLean").glob("*.lean")]
    for path in sources:
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text()):
            raise SystemExit(f"Unchecked declaration in {path}")
    command = ["lake", "env", "lean", "Audit.lean"]
    text = subprocess.check_output(command, text=True)
    lines = text.splitlines()
    if not lines or len(lines) != Path("Audit.lean").read_text().count("#print axioms"):
        raise SystemExit(text)
    for line in lines:
        if re.fullmatch(r"'[^']+' does not depend on any axioms", line):
            continue
        match = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", line)
        if not match or set(match[1].split(", ")) - ALLOWED:
            raise SystemExit(f"Unexpected axiom report: {line}")
    print(text, end="")


if __name__ == "__main__":
    audit()
