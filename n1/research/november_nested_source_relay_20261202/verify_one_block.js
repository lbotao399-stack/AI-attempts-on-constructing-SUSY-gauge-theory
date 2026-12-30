// Geometry/source check for the spin-seam fine-block comparison.
// Run: node verify_spin_seam.js
const mod=(x,n)=>(x%n+n)%n;
const dist=(x,y,n)=>Math.min(mod(x-y,n),mod(y-x,n));
const sign=(x,n,cut)=>mod(x+1,n)===cut?-1:1;
const assert=(v,m)=>{if(!v)throw Error(m)};
let seamCases=0, placement=0, traceCases=0;
for(let N=9;N<=60;N+=3){
 for(let cut=0;cut<N;cut+=3){
  const F=[1];for(let j=0;j<N;j++)F.push(F.at(-1)*sign(j,N,0)*sign(j,N,cut));
  assert(F[N]===1,"spin frame closes");
  for(let j=0;j<N;j++){
   assert(sign(j,N,cut)===F[j]*sign(j,N,0)*F[mod(j+1,N)],"edge signs");
   if(j%3!==2)assert(F[j]===F[j+1],"forest is inside a cell");
   seamCases++;
  }
 }
 for(let x=0;x<N;x++){
  const choices=[];for(let cut=0;cut<N;cut+=3)choices.push(cut);
  const cut=choices.find(s=>Math.min(dist(x,s,N),dist(x,s-1,N))>=Math.floor(N/2)-4);
  assert(cut!==undefined,"distant cell-face placement");placement++;
 }
}
// A two-Grassmann-components-per-site Gaussian with C=J and
// a scalar symmetric nearest-neighbor lift. The sign difference
// appears at the first winding order of log Pfaffian.
for(let N of [3,6,9,12]){
 const getTrace=(cut,k)=>{
  let tr=0n;
  for(let base=0;base<N;base++){
   let v=Array(N).fill(0n);v[base]=1n;
   for(let i=0;i<k;i++){
    const w=Array(N).fill(0n);
    for(let x=0;x<N;x++){
     const y=mod(x+1,N); const s=cut===null?1n:BigInt(sign(x,N,cut));
     w[y]+=s*v[x];w[x]+=s*v[y];
    }
    v=w;
   }
   tr+=v[base];
  }
  return tr;
 };
 for(let k=1;k<=N;k++){
  const diff=getTrace(0,k)-getTrace(null,k);
  assert(diff===(k===N?-4n*BigInt(N):0n),"first winding trace coefficient");
  traceCases++;
 }
}
const expected=[seamCases,placement,traceCases];
if(typeof console!=="undefined") console.log(expected);
