"""Corpus definition. Run only to reproduce the committed immutable manifest."""

import ast
import doctest
import hashlib
import json
from collections import defaultdict
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1] / ".deps/algorithms"
REV = "9059f70e80e3be3c987b9e7c20d63f5053b0d440"
GROUPS = "maths bit_manipulation sorts searches conversions dynamic_programming divide_and_conquer greedy_methods boolean_algebra project_euler geometry electronics physics".split()


def cases(f):
    result = []
    for ex in doctest.DocTestParser().get_examples(ast.get_docstring(f) or ""):
        try:
            c = ast.parse(ex.source, mode="eval").body
            if (
                not isinstance(c, ast.Call)
                or not isinstance(c.func, ast.Name)
                or c.func.id != f.name
                or c.keywords
                or len(c.args) != len(f.args.args)
            ):
                continue
            args = [ast.literal_eval(a) for a in c.args]
            if (
                all(
                    type(x) in (int, float, bool)
                    or type(x) == list
                    and all(type(t) == int for t in x)
                    for x in args
                )
                and len(str(args)) < 180
            ):
                result.append(args)
        except (SyntaxError, ValueError, TypeError):
            continue
    return result


def inventory():
    result = defaultdict(list)
    for group in GROUPS:
        for path in sorted((ROOT / group).glob("**/*.py")):
            try:
                tree = ast.parse(path.read_text())
            except SyntaxError:
                continue
            for f in tree.body:
                if (
                    not isinstance(f, ast.FunctionDef)
                    or not f.returns
                    or f.decorator_list
                    or f.name.startswith(("_", "test"))
                ):
                    continue
                a = f.args
                if (
                    not 1 <= len(a.args) <= 4
                    or a.posonlyargs
                    or a.vararg
                    or a.kwonlyargs
                    or a.kwarg
                ):
                    continue
                types = [ast.unparse(arg.annotation) if arg.annotation else "" for arg in a.args]
                if not set(types + [ast.unparse(f.returns)]) <= {
                    "int",
                    "float",
                    "bool",
                    "list[int]",
                }:
                    continue
                sample = cases(f)
                if not sample:
                    continue
                result[group].append(
                    dict(
                        file=str(path.relative_to(ROOT)),
                        name=f.name,
                        types=types,
                        sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                        calls=sample[:8],
                    )
                )
    return result


def freeze():
    candidates = inventory()
    rng = Random(20261216)
    manifest = []
    groups = {
        "maths": 46,
        "bit_manipulation": 15,
        "sorts": 5,
        "searches": 5,
        "conversions": 7,
        "dynamic_programming": 10,
        "divide_and_conquer": 3,
        "boolean_algebra": 7,
        "physics": 22,
    }
    for group, count in groups.items():
        pool = candidates[group]
        rng.shuffle(pool)
        byfile = {item["file"]: item for item in pool}
        picked = rng.sample(list(byfile.values()), count)
        manifest.extend(picked)
    rng.shuffle(manifest)
    for i, row in enumerate(manifest):
        row["id"] = f"p{i:03d}"
        row["split"] = "dev" if i < 96 else "heldout"
    return json.dumps(dict(revision=REV, routines=manifest), sort_keys=True, indent=2) + "\n"


if __name__ == "__main__":
    print(freeze(), end="")
