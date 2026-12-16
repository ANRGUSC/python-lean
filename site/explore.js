"use strict";
const el = id => document.getElementById(id);
const repo = "https://github.com/ANRGUSC/python-lean/blob/main/";
const source = "https://github.com/TheAlgorithms/Python/blob/9059f70e80e3be3c987b9e7c20d63f5053b0d440/";
const {rows, timing, saga} = window.report;
const pageSize = 10;
let era = 0, page = 0;
const esc = value => String(value).replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");

function toggle(id,update) {
  const buttons = [...el(id).children];
  buttons.forEach((b,i) => b.onclick = () => {
    buttons.forEach(x => x.setAttribute("aria-pressed", String(x === b)));
    update(i);
  });
  update(0);
}
function label(row,index) {
  if (row.reason) return "Rejected";
  return row.total === row.matches[index] ? "Agreement" : "Difference";
}
const colors = {Agreement:"#6de0bc",Difference:"#e99858",Rejected:"#567680"};
el("grid").innerHTML = rows.map((r,i) =>
  '<rect x="'+(i%20*16.5)+'" y="'+(Math.floor(i/20)*22)+'" width="13" height="18" rx="2" fill="'+colors[label(r,0)]+'"><title>'+esc(r.name)+" · "+label(r,0)+'</title></rect>').join("");

toggle("rev",i => {
  const count = saga[i].feasible_implies_minimum_violations;
  el("violations").textContent = count.toLocaleString("en-US");
  el("portion").style.width = (100*count/saga[i].feasible)+"%";
  el("booking").textContent = i ? "Committed" : "Tentative";
  el("booking").classList.toggle("fixed",!!i);
  el("outcome").textContent = i ? "The filter removes CPU 1. CPU 0 receives the job from tick 0 to tick 1." : "Querying CPU 1 raises ConstraintViolation. CPU 0 stays empty.";
  el("finding").textContent = i ? "The eligible minimum theorem holds for any valid schedule in the exact model." : "The scan succeeds exactly when every processor is eligible on valid inputs.";
  el("theorem").href = repo + "PyLean/" + (i ? "Patched" : "Correctness") + ".lean";
});
function summary(group,title) {
  const groupRows = rows.filter(r=>r.group===group);
  const certified = groupRows.filter(r=>!r.reason);
  const matched = certified.reduce((n,r)=>n+r.matches[era],0);
  const total = certified.reduce((n,r)=>n+r.total,0);
  return '<div class="split"><div class="kicker">'+title+'</div><strong>'+certified.length+' / '+groupRows.length+' certified</strong><small>'+matched+' / '+total+' calls matched · '+(groupRows.length-certified.length)+' rejected routines</small></div>';
}
function render() {
  const query = el("query").value.trim().toLowerCase();
  const subset = rows.filter(r => (!el("split").value || r.group===el("split").value) &&
     (!el("status").value || label(r,era)===el("status").value) &&
     [r.id,r.name,r.file,r.reason].join(" ").toLowerCase().includes(query));
  const offset=page*pageSize;
  el("routines").innerHTML = subset.slice(offset,offset+pageSize).map(r => {
    const status=label(r,era);
    const css=status==="Agreement"?"good":status==="Difference"?"warn":"off";
    const proof = era && r.group==="heldout" ? "regression/Heldout.lean" : "frozen/"+r.group+"/Certificates.lean";
    const delta = r.differences.length ? "<details><summary>Frozen witness</summary>"+r.differences.map(w =>
      "<p>Input "+esc(JSON.stringify(w.args))+"<br>Python "+esc(w.python.split("|")[0])+"<br>Lean "+esc(w.lean.split("|")[0])+"</p>").join("")+"</details>" : "";
    return '<tr><td><a target="_blank" rel="noopener" href="'+source+encodeURI(r.file)+'">'+esc(r.name)+'</a><small>'+r.id+" · "+esc(r.file.split('/')[0])+'</small></td><td>'+(r.group==="dev"?"Dev":"Held out")+'</td><td>'+(r.reason?"—":'<a href="'+repo+'artifacts/'+proof+'">Lean ↗</a>')+'</td><td>'+(r.reason?"—":r.matches[era]+' / '+r.total)+'</td><td><span class="'+css+'">'+status+'</span>'+(r.reason?'<small>'+esc(r.reason)+'</small>':"")+delta+'</td></tr>';
  }).join("") || '<tr><td colspan="5">No results. Try another filter.</td></tr>';
  el("total").textContent = (subset.length ? offset+1 : 0)+"–"+Math.min(offset+pageSize,subset.length)+" of "+subset.length+" routines";
  el("back").disabled = !page;
  el("more").disabled = offset+pageSize>=subset.length;
}
toggle("run",i => {
  era=i;
  page=0;
  el("runNote").textContent=i?"Regression only. Tuple handling and integer division changed after evaluation. The recursion difference remains.":"The 96 development routines informed the compiler. The other 24 were first evaluated after the compiler was frozen. Select a difference to inspect its witness.";
  el("splits").innerHTML=summary("dev","Development")+summary("heldout","Held out");
  render();
});
for (const key of ["query","status","split"]) el(key).oninput=()=>{page=0;render()};
el("reset").onclick=()=>{for (const k of ["query","status","split"]) el(k).value="";page=0;render()};
el("back").onclick=()=>{page--;render()};
el("more").onclick=()=>{page++;render()};
const names={dev:"Frozen development",heldout:"Frozen held out",dev_controls:"Development translation controls",heldout_controls:"Held-out translation controls",dev_replay:"Development regression",heldout_replay:"Held-out regression",direct:"Direct Lean check",nagini:"Nagini on 10 routines",schedules:"All scheduler comparisons",lean_proofs:"Cold project proof build",bounded:"Original HEFT check"};
el("timing").innerHTML=Object.entries(timing).map(([k,v])=>'<tr><td>'+esc(names[k]||k.replaceAll("_"," "))+'</td><td>'+v.seconds+' s</td><td>'+v.peak_rss_mib+' MiB</td></tr>').join("");
