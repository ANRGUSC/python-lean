"""Source-locked translation validation for small Python fragments."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEPS = ROOT / ".deps"
sys.path[:0] = [
    str(p)
    for p in (
        DEPS / "saga",
        DEPS / "PastaLean",
        DEPS / "lean-leanfran/langs/Python/src",
        DEPS / "stateright-frontends/python",
    )
]
