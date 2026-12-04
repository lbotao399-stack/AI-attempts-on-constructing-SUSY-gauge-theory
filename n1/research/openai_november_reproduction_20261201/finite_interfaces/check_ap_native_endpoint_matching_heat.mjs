// Exact periodic matching geometry; no gauge-weight or score assertions.
const N=84,D=14,patterns=[[0,1],[0,1,1,1],[0,0,0,1,2,3],[0,1,2,3,4,5],[0,0,0,1,2,3,4,4],[0,0,1,2,2,2,3,4]];
function* match(a){if(!a.length){yield [];return;}for(let j=1;j<a.length;j++)for(const m of match(a.slice(1,j).concat(a.slice(j+1))))yield [[a[0],a[j]],...m];}
const dis=(a,b)=>{const d=((a-b)%N+N)%N;return Math.min(d,N-d)};
let seed=7,checks=0;
for(const labels of patterns){
 const counts=labels.reduce((t,k)=>(t[k]=(t[k]||0)+1,t),{}),r=Object.values(counts).filter(n=>n%2).length/2;
 const ms=[...match(labels.map((_,i)=>i))];
 for(let t=0;t<128;t++){
  const positions=labels.map(k=>(seed=(48271*seed)%2147483647,k*D+seed%169-84));
  for(const m of ms){
   const edges=m.filter(([i,j])=>labels[i]!==labels[j]&&(counts[labels[i]]%2||counts[labels[j]]%2));
   if(edges.length<r)throw Error("odd exits");
   const charged=new Set(edges.slice(0,r).flat());
   if(charged.size!==2*r)throw Error("charged endpoints not distinct");
   const lower=r*D-[...charged].reduce((s,i)=>s+dis(positions[i],labels[i]*D),0);
   if(m.reduce((s,[i,j])=>s+dis(positions[i],positions[j]),0)<lower)throw Error("minimum matching bound");
   checks++;
  }
 }
}
console.log({checks});
