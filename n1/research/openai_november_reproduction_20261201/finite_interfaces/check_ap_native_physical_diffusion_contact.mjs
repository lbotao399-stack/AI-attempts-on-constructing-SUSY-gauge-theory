// Periodic proximity-cluster matching checks; no field/sampling claims.
const N=24,cutoffs=[0,1,2,3,5,8];let seed=73,checks=0,fixtures=0,oddFixtures=0;
const rng=()=> (seed=(48271*seed)%2147483647)%N;
const dist=(x,y)=>Math.max(...x.map((a,i)=>{let d=Math.abs(a-y[i]);return Math.min(d,N-d);}));
function* match(a){if(!a.length){yield [];return;}for(let j=1;j<a.length;j++)for(const m of match(a.slice(1,j).concat(a.slice(j+1))))yield [[a[0],a[j]],...m];}
for(const K of [2,4,6,8]){
 const ids=[...Array(K).keys()],ms=[...match(ids)];
 for(let t=0;t<400;t++){
   const x=ids.map(()=>Array.from({length:4},rng)),d=x.map(a=>x.map(b=>dist(a,b)));
   for(const cut of cutoffs){
     const c=ids.slice();
     for(const i of ids)for(const j of ids)if(d[i][j]<=cut && c[i]!==c[j]){const a=c[i],b=c[j];for(const k of ids)if(c[k]===b)c[k]=a;}
     const q=[...new Set(c)].filter(a=>c.filter(b=>a===b).length%2).length;
     fixtures++;if(q)oddFixtures++;
     for(const m of ms){
       const h=m.filter(([i,j])=>c[i]!==c[j]).length;
       if(2*h<q||2*m.reduce((s,[i,j])=>s+d[i][j],0)<q*(cut+1))throw Error("proximity matching");
       checks++;
     }
   }
 }
}
console.log({fixtures,oddFixtures,checks});
