"use strict";
(() => {
  const {study, grid} = window.packageStudy;
  const byId = id => document.getElementById(id);
  function row(id, values) {
    const tr = document.createElement("tr");
    for (const value of values) tr.insertCell().textContent = value.toLocaleString("en-US");
    byId(id).replaceChildren(tr);
  }
  function selector(id, caption, data, draw) {
    const select = byId(id);
    select.add(new Option(caption, ""));
    for (const name of Object.keys(data)) select.add(new Option(name, name));
    select.onchange = () => draw(data[select.value]);
    select.onchange();
  }
  selector("package-choice", "All four projects", study.projects, (r = study.total) => {
    row("package-body", [r.n, r.current, r.packages, r.py2lean, r.leanfran, r.packages_gate]);
    byId("overlap").textContent =
      `Python–Lean and PastaLean both elaborated ${r.both} definitions. Python–Lean alone covered ${r.packages-r.both} more and PastaLean alone covered ${r.py2lean-r.both} more. Leanfran recorded ${r.leanfran_tool_errors} tool errors.`;
  });
  const total = {};
  for (const [name, stats] of Object.entries(grid)) {
    if (name.includes("control")) continue;
    for (const [key,n] of Object.entries(stats)) total[key] = (total[key] || 0) + n;
  }
  selector("scheduler-choice", "All 39 schedulers", grid, (r = total) => {
    const {optimal=0, beaten=0, invalid=0, valid=0} = r;
    const timeouts = r["exception:TimeoutError"] || 0;
    const calls = Object.values(r).reduce((a,b) => a+b, 0) - valid;
    row("scheduler-body", [calls, optimal, beaten, invalid, calls-valid-invalid-timeouts, timeouts]);
    byId("quality").textContent = valid ?
      `${(100*optimal/valid).toFixed(1)}% of ${valid.toLocaleString("en-US")} valid returns were optimal. Invalid schedules and nonreturns receive no optimality credit.` :
      "No valid returns. Optimality is undefined for this selection.";
  });
})();
