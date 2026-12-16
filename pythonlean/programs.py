"""Keep the example application theorems attached to generated terms."""

import ast
from . import ROOT
from .compiler import HEADER, Compiler, select
from .corpus import corpus
from .patch import fetch


def programs():
    yield HEADER + "\nnamespace PyLean.Apps\n"
    for r, _path, m, f in corpus("dev"):
        if r["id"] in {"p036", "p053", "p056"}:
            yield Compiler(m, f).generate(r["id"])
    m = ast.parse(fetch("saga/__init__.py"))
    yield Compiler(m, select(m, "_finish_time")).generate("finish75")
    m = ast.parse((ROOT / "examples/effects.py").read_text())
    for f in m.body:
        yield Compiler(m, f).generate(f.name)
    yield "end PyLean.Apps\n"


def generate():
    return "\n".join(
        line for chunk in programs() for line in chunk.split("\n") if not line.startswith("#print")
    )


if __name__ == "__main__":
    (ROOT / "PyLean/Programs.lean").write_text(generate())
