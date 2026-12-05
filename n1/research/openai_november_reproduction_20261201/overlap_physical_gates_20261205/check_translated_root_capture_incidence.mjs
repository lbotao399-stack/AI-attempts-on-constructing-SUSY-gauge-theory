// Exact periodic translated path hit incidence. AP seam contributes common sign.
console.log((()=>{
const A=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const flat=(N,f)=>{for(let x=0;x<N;x++)for(let y=0;y<N;y++)for(let z=0;z<N;z++)for(let t=0;t<N;t++)f([x,y,z,t])};
const key=(x,i)=>x.join(",")+":"+i;
let shape=0,inc=0,union=0;
for(const b of [3,9]){
 const N=2*b, V=N**4;
 const edits=new Set([key([0,0,0,0],0),key([1,0,0,0],0),key([1,2,1,0],3)]);
 for(const leaf of [[b-1,b-1,b-1,b-1],[b-1,1,0,b-2],[1,b-1,0,b-1],[0,0,0,b-1]]) {
  const path=[]; let q=[0,0,0,0];
  for(let block=b/3;block>=1;block/=3)for(let i=0;i<4;i++){
   const dst=block*Math.floor(leaf[i]/block);
   while(q[i]<dst){path.push([q.slice(),i]);q[i]++;}
  }
  if(path.length!==leaf.reduce((a,b)=>a+b,0))throw Error("not monotone");shape++;
  let total=0,hit=0;
  flat(N,s=>{
   let n=0;
   for(const [p,i] of path) n+=+edits.has(key(p.map((x,j)=>(x+s[j])%N),i));
   total+=n;hit+=+(n>0);
  });
  const expected=path.reduce((a,[,i])=>a+(i===0?2:i===3?1:0),0);
  if(total!==expected)throw Error("translation multiplicity");inc++;
  if(hit>total || hit>V)throw Error("hit bound");union++;
 }
}
return {shape,inc,union};})());
