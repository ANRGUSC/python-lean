"use strict";
const $=id=>document.getElementById(id);
const {study}=window;
$("outcome").textContent="Across all three populations, "+study.repaired.length+" previously unsuccessful calls now agree. All "+study.replayed+" previously executed probes and "+study.controls+" new directed cases matched in the follow-up. These examples were already known. The other 1,725 available probes remain untested.";
let split="eval", page=0, shown=[];
const PAGE=10;
function node(type,text,cls){
  const el=document.createElement(type);
  el.textContent=text;
  if(cls)el.className=cls;
  return el;
}
function selectSplit(value){
  split=value;
  for(const b of document.querySelectorAll("#splits button"))b.setAttribute("aria-pressed",String(b.dataset.set===value));
  const {metrics:m,legacy:l,time:t,rows}=study[value];
  $("scores").replaceChildren();
  for(const [key,label] of [["certified","Compiler certificates"],["tested","With replay"],["all_match","Every probe matched"]]){
    const box=node("article",""),num=node("strong",m[key]+" ");
    num.append(node("em","/ "+m.routines+"  ·  "+(100*m[key]/m.routines).toFixed(1)+"%"));
    box.append(node("b",label),num);
    for(const obj of [m,l]){
      const bar=node("div","","bar"+(obj===l?" old":""));
      bar.title=label+" · "+(obj===l?"earlier ":"extended ")+obj[key];
      const fill=node("span","");
      fill.style.width=100*obj[key]/m.routines+"%";
      bar.append(fill);box.append(bar);
    }
    box.append(node("em","Earlier · "+l[key]));
    $("scores").append(box);
  }
  $("runtime").textContent="Extended · "+t.seconds.toFixed(2)+" s · "+t.peak_rss_mib+" MiB peak RSS";
  $("calls").textContent=m.matched+" of "+m.run+" executed calls matched across "+m.calls+" available probes. "+(m.run-m.matched)+" calls differed or reached a model limit. "+(m.certified-m.tested)+" certified functions had no replay."+(value==="humaneval"?" These are literal examples from canonical solutions, separate from the official test suite.":"");
  $("coverage").textContent="Elaborated definitions only · PastaLean "+rows.filter(x=>x[10]==="elaborated").length+", Python–Lean "+rows.filter(x=>x[11]).length+", Leanfran "+rows.filter(x=>x[8]).length+" of "+rows.length+". Only "+m.certified+" Python–Lean definitions passed the separate domain gate.";
  $("project").replaceChildren(new Option("All projects",""),...[...new Set(rows.map(x=>x[1]))].sort().map(k=>new Option(k,k)));
  $("query").value="";$("filter").value="all";filter();
}
function filter(){
  const q=$("query").value.toLowerCase(), project=$("project").value, f=$("filter").value;
  shown=study[split].rows.filter(([id,pr,n,reject,total,run,ok,,lean,,backend,emitted])=>{
    const keep={all:true,cert:!reject,miss:run>ok,clean:ok===total&&total>0,none:!run&&!reject,rejected:!!reject,only:!!reject&&lean,pasta:backend==="elaborated"&&!emitted,ours:backend!=="elaborated"&&emitted,both:backend==="elaborated"&&emitted};
    return keep[f]&&(!project||pr===project)&&(id+" "+n+" "+reject).toLowerCase().includes(q);
  });
  page=0;render();
}
function render(){
  $("grid").replaceChildren();
  const first=page*PAGE;
  for(const [id,pr,n,reject,total,run,ok,old,lean,pasta,backend,emitted] of shown.slice(first,first+PAGE)){
    const r=node("tr",""),cell=node("td",""),button=node("button",n);
    button.onclick=()=>{
      $("subject").textContent=n;
      $("detail").textContent=id+" · "+pr+" · "+(reject?"Rejected — "+reject:"Compiler theorem checked. "+ok+" matches in "+run+" executions from "+total+" inputs.")+" Earlier compiler "+(old?"accepted.":"did not accept.");
      $("detail").textContent+=" PastaLean frontend "+(pasta?"retained the name":"did not retain the name")+". Backend result · "+backend+". Python–Lean definition "+(emitted?"elaborated.":"did not elaborate.");
      const ws=study[split].witnesses.filter(w=>w.probe.startsWith(id+"."));
      $("trace").textContent=ws.map(w=>w.probe+"   "+JSON.stringify(w.args)+"\nPython  "+w.python+"\nLean    "+w.lean+(study.repaired.includes(w.probe)?"\nLater replay    matched after refinement":"")).join("\n\n");
      $("trace").hidden=ws.length===0;
      document.querySelector("dialog").showModal();
    };
    cell.append(button,node("div",id+" · "+pr));
    r.append(cell,node("td",reject?(emitted?"Outside domain":"Rejected"):"Certificate",reject?"":"good"),
      node("td",reject?"—":!run?"No replay":ok+" / "+total,run>ok?"bad":""),
      node("td",lean?"Elaborated":"—"),node("td",backend==="elaborated"?"Elaborated":pasta?"IR only":"—"));
    $("grid").append(r);
  }
  $("count").textContent=shown.length?(first+1)+"–"+Math.min(first+PAGE,shown.length)+" of "+shown.length:"No programs match";
  $("prev").disabled=!page;$("next").disabled=first+PAGE>=shown.length;
}
$("download").onclick=()=>{
  const csv=["id,project,name,rejection,probes,replayed,matched,earlier_cert,leanfran_elaborated,pasta_named_ir,pasta_backend,transfer_elaborated",...shown.map(r=>r.map(v=>'"'+String(v).replaceAll('"','""')+'"').join(","))].join("\r\n");
  const a=node("a","");a.href=URL.createObjectURL(new Blob([csv],{type:"text/csv"}));a.download=split+"-programs.csv";a.click();setTimeout(()=>URL.revokeObjectURL(a.href),5000);
};
$("next").onclick=()=>{page++;render()};
$("prev").onclick=()=>{page--;render()};
for(const b of document.querySelectorAll("#splits button"))b.onclick=()=>selectSplit(b.dataset.set);
for(const id of ["query","project","filter"])$(id).oninput=filter;
selectSplit(split);
study.graph.forEach((row,i)=>{
  const a=node("article","");
  a.append(node("b",i?"PR #75 · feasible graphs completed":"Original · feasible graphs completed"),node("strong",row.complete+" / "+row.feasible),
  node("div",row.feasible_aborted+" aborted despite a feasible placement"),node("p",row.lean_agreement+" / "+row.graphs+" Python and Lean schedules or failure prefixes agreed."));
  $("graphs").append(a);
});
study.trace.forEach((schedule,i)=>{
  $("chart").append(node("b",i?"Feasible alternative · 8 ticks":"HEFT · 10 ticks"));
  for(const {node:cpu,tasks} of schedule){
    const lane=node("div","","lane");lane.append(node("label","CPU "+cpu));
    for(const {start,stop,task} of tasks){
      const box=node("span","T"+task,"task"+task);
      box.style.gridColumn=(start+2)+" / "+(stop+2);box.title="Task "+task+" · ["+start+", "+stop+")";lane.append(box);
    }
    if(!tasks.length){const idle=node("small","idle");idle.style.gridColumn="2 / 12";lane.append(idle)}
    $("chart").append(lane);
  }
  const line=node("div","","lane");line.append(node("label","Tick"));
  for(let k=0;k<10;k++)line.append(node("u",k));
  $("chart").append(line);
});
for(const [target,data,cap] of [["matrix",study.suite,26],["stochastic",study.samples,52]]){
  for(const [name,values] of Object.entries(data).sort()){
    const row=node("tr","");row.append(node("td",name));
    for(const x of values)row.append(node("td",x,x===cap?"good":"bad"));
    $(target).append(row);
  }
}

const goal=$("goal");
for(const f of new Set(study.paired.map(r=>r.name))) goal.add(new Option(f,f));
goal.onchange=()=>{
  const rows=study.paired.filter(r=>r.name===goal.value);
  $("clause").replaceChildren(node("code",rows[0].spec),node("span"," · "+rows[0].observations+" directed Python calls"));
  $("pairdata").replaceChildren();
  for(const [id,name] of [["lean","Python–Lean"],["nagini","Nagini"]]){
    const pos=rows.find(r=>r.method===id&&!r.mutant);
    const neg=rows.find(r=>r.method===id&&r.mutant);
    const tr=node("tr","");
    tr.append(node("td",name),node("td",pos.status,"good"),node("td",neg.status),
      node("td",pos.seconds.toFixed(3)+" s"),node("td",pos.peak_rss_mib.toFixed(1)+" MiB"));
    $("pairdata").append(tr);
  }
};
goal.onchange();
