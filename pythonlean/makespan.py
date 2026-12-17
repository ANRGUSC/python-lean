"""Generate global optimum lower bounds and attaining witnesses for finite graphs."""

from collections import Counter, defaultdict
import json, gzip
from itertools import permutations, product
from hashlib import sha256
from . import ROOT
from .ledger import render, number, DEST
from .corpus import save
from .bench import measure


def best(j):
    n = len(j["cost"])
    options = []
    for order in permutations(range(n)):
        if any(order.index(u) >= order.index(v) for u, v, _ in j["edges"]):
            continue
        for cpus in product(range(2), repeat=n):
            if j["prefix"] and cpus[0] != 0:
                continue
            if j["masks"] and any(not (j["masks"][i] & (1 << p)) for i, p in enumerate(cpus)):
                continue
            rows = [dict(node=i, tasks=[]) for i in range(2)]
            end = [0] * n
            free = [j["now"]] * 2
            for i in order:
                p = cpus[i]
                start = max(
                    [free[p]]
                    + [
                        end[u] + d * (j["finite_local"] or cpus[u] != p)
                        for u, v, d in j["edges"]
                        if v == i
                    ]
                )
                free[p] = end[i] = start + number(j["cost"][i] / j["speed"][p])
                rows[p]["tasks"].append(dict(task=i, start=start, stop=end[i]))
            options.append((max(end), rows))
    return min(options, key=lambda x: x[0])


def bound(idx, j):
    span, rows = best(j)
    p, x = render(j, rows)
    lines = [
        f"def graph{idx} : Problem := {p}",
        f"def plan{idx} : List Job := {x}",
        f"theorem good{idx} : Valid graph{idx} plan{idx} := (reflect _ _).mp rfl",
        f"theorem sharp{idx} : Optimal graph{idx} plan{idx} := by",
        f"  refine ⟨good{idx},?_⟩",
        "  intro ys ok",
        f"  change {span} ≤ makespan ys",
    ]
    for i, w in enumerate(j["cost"]):
        lines.append(f"  obtain ⟨a{i},m{i},e{i}⟩ := present ok {i} (by decide)")
        lines.append(f"  have b{i} := below m{i}")
        lines.append(f"  have d{i} := two ok m{i} rfl {i} {number(w)} e{i} rfl (by decide)")
        if j["now"]:
            lines.append(f"  have r{i} : {j['now']} ≤ a{i}.start := releases ok m{i} rfl")
        if i == 0 and j["prefix"]:
            lines.append("  have pinned := resumed ok m0 rfl e0")
        if j["masks"] and j["masks"][i] == 1:
            lines.append(f"  have pin{i} := eligible ok m{i} {i} e{i} rfl")
    fork = len(j["cost"]) == 4 and not any((u, v) == (1, 2) for u, v, _ in j["edges"])
    if fork:
        lines.append("  have sep := separate ok m1 m2 (by rw [e1,e2]; decide)")
    for u, v, d in j["edges"]:
        if (fork and (u, v) == (0, 3)) or (not fork and v != u + 1):
            continue
        meth = "arrives" if j["finite_local"] else "ready"
        lines.append(f"  have t{u}{v} := {meth} ok m{u} m{v} (d:={d}) (by rw [e{u},e{v}]; decide)")
        if j["finite_local"]:
            lines.append(f"  change a{u}.stop + {d} ≤ a{v}.start at t{u}{v}")
    if not fork and not j["prefix"] and not j["masks"]:
        for i in range(len(j["cost"])):
            lines.append(
                f"  have min{i} : a{i}.start + {number(j['cost'][i] / 2)} ≤ a{i}.stop := by cases d{i} <;> omega"
            )
        if not j["finite_local"]:
            for i in range(len(j["cost"]) - 1):
                lines.append(f"  have link{i} := t{i}{i + 1}.1")
        lines.append("  clear " + " ".join(f"d{i}" for i in range(len(j["cost"]))))
        if not j["finite_local"]:
            lines.append("  clear " + " ".join(f"t{i}{i + 1}" for i in range(len(j["cost"]) - 1)))
    lines.append("  omega")
    return span, lines


def cases():
    data = gzip.decompress((ROOT / "artifacts/ledger/raw.jsonl.gz").read_bytes())
    for line in data.splitlines():
        name, group, j, out, issues = json.loads(line)
        if not issues:
            yield name, j, out["schedule"]
    for r in json.loads((ROOT / "artifacts/dags/smt.json").read_text()):
        obs = r["observation"]
        yield "SMTScheduler (finite control)", obs["input"], obs["python"]["schedule"]


def generate():
    chunks = {}
    header = ["import PyLean.Makespan", "open PyLean.Ledger", "set_option maxHeartbeats 4000000"]
    stats = defaultdict(Counter)
    graphs, plans, refs = {}, {}, []
    for name, j, rows in cases():
        p, x = render(j, rows)
        if p not in graphs:
            i = len(graphs)
            optimum, code = bound(i, j)
            graphs[p] = (i, optimum)
            chunks.setdefault(i // 12, header.copy()).extend(code)
        i, optimum = graphs[p]
        lines = chunks[i // 12]
        span = number(max(t["stop"] for row in rows for t in row["tasks"]))
        if span < optimum:
            raise ValueError("candidate better than proposed optimum")
        stats[name]["optimal" if span == optimum else "beaten"] += 1
        key = (p, x)
        if key not in plans:
            k = len(plans)
            plans[key] = k
            lines.append(f"def observed{k} : List Job := {x}")
            lines.append(f"theorem legal{k} : Valid graph{i} observed{k} := (reflect _ _).mp rfl")
            if span == optimum:
                lines.append(
                    f"theorem best{k} : Optimal graph{i} observed{k} := ⟨legal{k},sharp{i}.2⟩"
                )
            else:
                lines.append(
                    f"theorem worse{k} : ¬Optimal graph{i} observed{k} := beaten good{i} (by decide)"
                )
        refs.append(plans[key])
    return ["\n".join(chunk) + "\n" for chunk in chunks.values()], dict(
        stats=stats, graphs=len(graphs), plans=len(plans), proof_id=refs
    )


if __name__ == "__main__":
    DEST.mkdir(exist_ok=True, parents=True)
    chunks, summary = generate()
    timings = []
    for i, text in enumerate(chunks):
        file = DEST / f"Bounds{i}.lean"
        file.write_text(text)
        timings.append(measure(str(i), ["lake", "env", "lean", "-j2", str(file)]))
    save(
        DEST / "bounds.json",
        dict(**summary, sha256=[sha256(text.encode()).hexdigest() for text in chunks]),
    )
    save(
        DEST / "bound_timing.json",
        dict(
            seconds=sum(r["seconds"] for r in timings),
            peak_rss_mib=max(r["peak_rss_mib"] for r in timings),
        ),
    )
