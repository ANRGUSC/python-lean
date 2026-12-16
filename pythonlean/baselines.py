"""Controls. Keep frontend emission, Lean elaboration and contract checking separate."""

import argparse
import ast
import contextlib
import io
import json
import subprocess
from time import monotonic

from .corpus import OUT, DEPS, corpus, original, save, python_call, lean
from .pure import Fn, Translator, translate_to_json

CONTROL = {"p036": "triangular", "p052": "even", "p056": "signum"}


def replay_leanfran(r, fn, code, file, row):
    from .compiler import bits

    file.write_text(
        file.read_text()
        + """
def errName : Py.Exc → String
  | .indexError => "IndexError"
  | .zeroDivisionError => "ZeroDivisionError"
  | .assertionError => "AssertionError"
  | .valueError _ => "ValueError"
  | .other n => n
  | .nonTermination => "!timeout"
"""
    )
    show = {
        "int": '"i" ++ toString v',
        "bool": "toString v",
        "float": '"f" ++ toString v.toBits.toNat',
        "list[int]": '"[" ++ String.intercalate "," (v.map toString) ++ "]"',
    }[ast.unparse(fn.node.returns)]
    expected = {}
    for i, xs in enumerate(r["calls"]):
        args = []
        for x, t in zip(xs, r["types"], strict=True):
            if t == "float" and type(x) in (float, int):
                args.append(f"(Float.ofBits {bits(float(x))})")
            elif (
                (type(x) is int and t == "int")
                or (type(x) is list and t == "list[int]")
                or (type(x) is bool and t == "bool")
            ):
                args.append("(" + str(x).lower() + ")")
            else:
                break
        else:
            call = r["id"] + " " + " ".join(args)
            expr = (
                f'match {call} with | .ok v => {show} | .error e => "error " ++ errName e'
                if fn.fails
                else f"let v := {call}; {show}"
            )
            with file.open("a") as h:
                h.write(f'#eval IO.println ("@{i} " ++ ({expr}))\n')
            expected[f"@{i}"] = python_call(fn.fn, xs).split("|")[0]
    actual = dict(s.split(" ", 1) for s in lean(file).splitlines() if s.startswith("@"))
    row["typed"] = len(expected)
    row["matches"] = sum(v == actual.get(k) for k, v in expected.items())
    row["differences"] = {k: [v, actual.get(k)] for k, v in expected.items() if v != actual.get(k)}


def frontends(split):
    dest = OUT / split
    dest.mkdir(exist_ok=True, parents=True)
    lib = (DEPS / "lean-leanfran/langs/Python/src/leanfran/lean/LeanPythonLib/Py.lean").read_text()
    rows = []
    for r, path, m, f in corpus(split):
        k = r["id"]
        row = dict(id=k, pasta_ir=False, leanfran_emit=False, leanfran_elab=False)
        rows.append(row)
        src = ast.get_source_segment(path.read_text(), f)
        t = monotonic()
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                ir = json.loads(translate_to_json(src))
            row["pasta_ir"] = any(n.get("name") == f.name for n in ir["body"])
        except Exception as ex:
            row["pasta_reason"] = type(ex).__name__
        row["pasta_ms"] = round(1000 * (monotonic() - t), 2)
        t = monotonic()
        try:
            fn = Fn(original(path, m, f), k)
            code = Translator([fn]).definition(fn)
            row["leanfran_emit"] = True
            file = dest / ("leanfran_" + k + ".lean")
            file.write_text(lib + "\n" + code + "\n")
            lean(file)
            row["leanfran_elab"] = True
            replay_leanfran(r, fn, code, file, row)
        except Exception as ex:
            row["leanfran_reason"] = type(ex).__name__
        row["leanfran_ms"] = round(1000 * (monotonic() - t), 2)
    metrics = {
        k: sum(row[k] for row in rows) for k in ["pasta_ir", "leanfran_emit", "leanfran_elab"]
    }
    for k in ("typed", "matches"):
        metrics[k] = sum(r.get(k, 0) for r in rows)
    print(metrics)
    save(dest / "controls.json", dict(metrics=metrics, rows=rows))


def nagini():
    rows = []
    dest = OUT / "nagini"
    dest.mkdir(exist_ok=True, parents=True)
    for r, path, _m, f in corpus("dev"):
        k = r["id"]
        if k not in [*CONTROL, "p002", "p015", "p016", "p038", "p047", "p078", "p079"]:
            continue
        file = dest / (k + ".py")
        file.write_text(ast.get_source_segment(path.read_text(), f) + "\n")
        t = monotonic()
        try:
            res = subprocess.run(["nagini", str(file)], capture_output=True, text=True, timeout=90)
            log = res.stdout + res.stderr
            file.with_suffix(".log").write_text(log)
            status = (
                "verified"
                if res.returncode == 0 and "Verification successful" in log
                else "translation failure"
                if "Translation failed" in log
                else "verification failure"
                if "Verification failed" in log
                else "error"
            )
        except subprocess.TimeoutExpired:
            status = "timeout"
        rows.append(dict(id=k, status=status, seconds=round(monotonic() - t, 2)))
        print(rows[-1], flush=True)
    save(dest / "report.json", rows)


def direct():
    dest = OUT / "direct"
    dest.mkdir(exist_ok=True, parents=True)
    file = dest / "Direct.lean"
    body = open("comparison/Direct.lean").read() + "\nopen Direct\n"
    cases = {}
    for r, path, m, f in corpus("dev"):
        k = r["id"]
        if k not in CONTROL:
            continue
        fn = original(path, m, f)
        for i, args in enumerate(r["calls"]):
            if type(args[0]) is not int:
                continue
            key = k + "." + str(i)
            cases[key] = python_call(fn, args).split("|")[0]
            call = f"{CONTROL[k]} ({args[0]})"
            code = {
                "p036": f'match {call} with | .error e => "error " ++ e | .ok n => "i" ++ toString n',
                "p052": f"toString ({call})",
                "p056": f'"i" ++ toString ({call})',
            }[k]
            body += f'#eval IO.println ("@{key} " ++ ({code}))\n'
    file.write_text(body)
    log = lean(file)
    actual = dict(s[1:].split(" ", 1) for s in log.splitlines() if s.startswith("@"))
    if cases != actual:
        raise AssertionError((cases, actual))
    save(
        dest / "report.json",
        dict(
            development=list(CONTROL),
            application_theorems=3,
            integer_cases=len(cases),
            matched=len(cases),
            preservation_proofs=0,
            authoring_tokens=None,
        ),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["direct", "nagini", "dev", "heldout"])
    mode = p.parse_args().mode
    if mode == "direct":
        direct()
    elif mode == "nagini":
        nagini()
    else:
        frontends(mode)
