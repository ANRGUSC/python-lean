"""Two unmodified production predicates in the frozen development panel."""

import argparse
from itertools import product
from . import ROOT
from .extended import Extended, PREAMBLE
from .panel import subjects
from .transfer import DEST, check_batch, observe
from .compiler import val

EXPECTED = {"d0625": "is_valid_field_name", "d0655": "is_valid_privateattr_name"}


def main():
    from pydantic._internal import _fields

    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    programs, experiments, refs = [], [], {}
    for r, _, m, f in subjects("dev"):
        k = r["id"]
        if k not in EXPECTED:
            continue
        assert r["project"] == "pydantic" and EXPECTED[k] == f.name
        programs.append(Extended(m, f).generate(k))
        fn = getattr(_fields, f.name)
        for i, chars in enumerate(chars for n in range(5) for chars in product("_aβ0", repeat=n)):
            s = "".join(chars)
            refs[f"{k}.{i}"] = observe(fn, [s])
            experiments.append(
                f'#eval IO.println ("@{k}.{i} " ++ displayE (target {k} 1 [{val(s)}]))\n'
            )
    src = (
        PREAMBLE
        + "namespace PyLean.Names\n\n"
        + "".join(programs)
        .replace("#print axioms d0625_preserves\n", "")
        .replace("#print axioms d0655_preserves\n", "")
        + "\nend PyLean.Names\n"
    )
    path = ROOT / "PyLean/Names.lean"
    if not args.check:
        path.write_text(src)
        return
    if path.read_text() != src:
        raise ValueError("generated program drift")
    DEST.mkdir(exist_ok=True, parents=True)
    got, _ = check_batch(programs + experiments, PREAMBLE, DEST / "names.lean", list(EXPECTED))
    if got != refs or len(got) != 682:
        raise ValueError("name classification disagreement")
    print("Pydantic field predicates agree on 682 calls")


if __name__ == "__main__":
    main()
