"""Source-locked translation validation for small Python fragments."""

from pathlib import Path
import sys
import os

ROOT = Path(__file__).resolve().parents[1]
DEPS = ROOT / ".deps"
sys.path[:0] = [
    str(p)
    for p in (
        DEPS / ("saga75" if os.environ.get("SAGA_REVISION") == "pr75" else "saga"),
        DEPS / "property-scout",
        DEPS / "PastaLean",
        DEPS / "lean-leanfran/langs/Python/src",
        DEPS / "stateright-frontends/python",
    )
]
