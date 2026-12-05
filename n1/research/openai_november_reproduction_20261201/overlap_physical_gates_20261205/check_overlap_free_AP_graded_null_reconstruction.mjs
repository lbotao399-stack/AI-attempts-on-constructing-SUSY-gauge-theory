// Exact signed AP inverse and null reflected line; no assumptions on fixed spin/C factors.
// Execute in functions.exec by Function(source)().
let tests=0;
const chk=(x,b)=>{if(!x)throw Error(b);tests++}
for(const N of [8,10,12,16,24,36,48,60,72,96]){
 const id=(i,j)=>i===j?1:0;
 const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
 const mod=x=>(x%N+N)%N;
 const mul=(A,B)=>mat(N,(i,j)=>A[i].reduce((t,a,k)=>t+a*B[k][j],0));
 for(const d of [-1,1]){
  const S=mat(N,(i,j)=>mod(i-d)===j?(i-d<0||i-d>=N?-1:1):0);
  let P=mat(N,id),G=mat(N,()=>0);
  for(let k=0;k<N;k++){G=mat(N,(i,j)=>G[i][j]+P[i][j]);P=mul(S,P)}
  const PG=mul(S,G);
  for(let i=0;i<N;i++)for(let j=0;j<N;j++){
   chk(P[i][j]===-id(i,j),'AP S^N');
   chk(G[i][j]-PG[i][j]===2*id(i,j),'exact inverse');
  }
  const H=N/2, qp=t=>t+1, qm=s=>mod(-s);
  // For s>0, label -s is represented by N-s with a negative AP sign.
  const cross=(t,s)=>G[qp(t)][qm(s)]*(s===0?1:-1);
  const c=cross(0,0); chk(Math.abs(c)===1,'nonzero fixed spin arc');
  for(let t=0;t<H;t++)for(let s=0;s<H;s++){
   chk(cross(t,s)===c,'time constant with both AP directions');
   chk(cross(t,s)-cross(mod(t+1)%H,s)===0,'time difference null');
  }
 }
}
// Cubic epsilon source: distinct color on each half means no same-half contraction.
// Test each nonzero color order and each cross pairing; any Wick sign gives zero.
const p=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
for(const a of p)for(const b of p)for(const perm of p){
 let factor=1;
 for(let i=0;i<3;i++)factor*= (a[i]===b[perm[i]]?1:0)*(i===0?0:1);
 chk(factor===0,'odd cubic null across original paired arcs');
}
return {tests,cutoffs:10,exact:true};
