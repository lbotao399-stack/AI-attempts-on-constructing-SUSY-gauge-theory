// Exact geometry and flat-history obstruction for centered October reference.
const ok=(x,m)=>{if(!x)throw Error(m)};
const mod=(x,n)=>(x%n+n)%n;
const key=x=>x.join(",");
let endpoints=0,stageEdges=0,repeatedPaths=0,totalEdges=0;
for(const b of [3,9,27,81]){
 const stage=new Map(),all=new Map();
 const f=(x)=>{
  endpoints++;
  let p=[...x],len=0,repeated=false;
  const wholePath=new Set();
  for(let w=1;w<b;w*=3){
   const d=p.map(a=>mod(a/w+1,3)-1);
   const r=3*w,center=p.map((a,k)=>a-d[k]*w),R=(r-1)/2;
   const stepSeen=new Set();
   ok(center.every((a,k)=>Math.abs(a-x[k])<=R),"endpoint not in claimed scale cell");
   for(let mu=0;mu<4;mu++){
    const dir=-d[mu];
    for(let i=0;i<Math.abs(d[mu])*w;i++){
     const q=p.map((a,k)=>a+(mu===k?dir:0));
     ok(q.every((a,k)=>Math.abs(a-center[k])<=R),"stage exits scale cell");
     const loc=key(dir>0?p:q)+":"+mu, slot=r+"/"+loc, own=key(center);
     if(wholePath.has(loc))repeated=true;
     wholePath.add(loc);
     ok(!stepSeen.has(loc),"stage repeated same edge");stepSeen.add(loc);
     const old=stage.get(slot)??[own,0];
     ok(old[0]===own,"edge used in two cells at same scale");
     stage.set(slot,[own,old[1]+1]);all.set(loc,(all.get(loc)??0)+1);
     p=q;len++;
    }
   }
   ok(p.every((a,k)=>a===center[k]),"stage missed center");
  }
  ok(p.every(a=>a===0)&&len<=2*(b-1),"centered path geometry");
  if(repeated)repeatedPaths++;
 };
 if(b<=9){const R=(b-1)/2;
  for(let a=-R;a<=R;a++)for(let c=-R;c<=R;c++)
   for(let d=-R;d<=R;d++)for(let e=-R;e<=R;e++)f([a,c,d,e]);
 }else{
  const R=(b-1)/2;
  for(let t=0;t<b;t++)f([t,7*t+2,11*t+7,20*t+8].map(v=>mod(v,b)-R));
 }
 for(const [k,[own,c]] of stage){const r=Number(k.split("/")[0]);ok(c<=r**4,"scale multiplicity");stageEdges++;}
 for(const count of all.values()){ok(80*count<=81*b**4,"weighted sum bound");totalEdges++;}
}
ok(repeatedPaths>0,"fixture must exercise backtracking");
// Complete roots-of-unity ladder, interpreted in Z[z]/(z^81-1):
// (1-z) times the transverse sum is literally zero.
const phases=new Set();
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)for(let d=0;d<3;d++)
 phases.add(mod(a+3*b+9*c+27*d-40,81));
const p=new Int8Array(81);
for(const x of phases){p[x]++;p[(x+1)%81]--;}
ok(phases.size===81&&p.every(x=>x===0),"81-site transverse sum");
const receipt=[endpoints,stageEdges,totalEdges,repeatedPaths,phases.size];
if(typeof console!=="undefined")console.log(receipt);
