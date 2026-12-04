import assert from 'node:assert/strict';
const times=[4,54,17,72,101],N=120;
const dist=(a,b)=>Math.min(Math.abs(times[a]-times[b]),N-Math.abs(times[a]-times[b]));
let checked=0, connected=0;
function run(grades){
 const stubs=grades.flatMap((q,i)=>Array.from({length:q},()=>i));
 function step(rest,pairs){
  if(rest.length===0){
   const e=pairs.filter(([i,j])=>i!==j);
   const adj=grades.map(()=>[]),degrees=grades.map(()=>0);
   for(const [i,j] of e){adj[i].push(j);adj[j].push(i);degrees[i]++;degrees[j]++;}
   if(degrees[0]!==3||degrees[1]!==3)return;
   const active=degrees.slice(2).filter(x=>x!==0).length;
   const ds=[0];let vis=new Set(ds);
   for(let i=0;i<ds.length;i++) for(const k of adj[ds[i]])if(!vis.has(k)){vis.add(k);ds.push(k);}
   assert(vis.has(1));checked++;
   if(!ds.some(i=>i>=2))return;
   assert(e.length>=active+3);checked++;connected++;
   if(active===1){assert(e.filter(([i,j])=>2*dist(i,j)>=dist(0,1)).length>=3);checked++;}
   else {assert(e.some(([i,j])=>(active+1)*dist(i,j)>=dist(0,1)));checked++;}
   return;
  }
  for(let j=1;j<rest.length;j++)step(rest.slice(1,j).concat(rest.slice(j+1)),pairs.concat([[rest[0],rest[j]]]));
 }
 step(stubs,[]);
}
for(const v of [[3,3,2],[3,3,4],[3,3,6],[3,3,2,2],[3,3,2,4],[3,3,2,2,2]])run(v);
for(let s=1;s<=42;s++)for(let d=2;d<=10;d+=2){
 for(let e=s;e<=s*d/2;e++){
  let n=1n;for(let p=1;p<2*e;p+=2)n*=BigInt(p);
  assert(n<=BigInt(d*s)**BigInt(e));checked++;
 }
}
console.log({checked,connected});
