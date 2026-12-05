// Exact integer tests: quaternion-compatible rectangular chiral compression,
// off-block contact budget, and monotone history interpolation.
const Z=n=>Array.from({length:n},()=>Array(n).fill(0n));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,i)=>s+x*B[i][j],0n)));
function det(A){A=A.map(r=>r.slice());let s=1n,d=1n;
for(let i=0;i<A.length-1;i++){let p=i;while(p<A.length&&A[p][i]===0n)p++;
if(p===A.length)return 0n;if(p!==i){[A[i],A[p]]=[A[p],A[i]];s=-s}
const x=A[i][i];for(let j=i+1;j<A.length;j++)for(let k=i+1;k<A.length;k++)A[j][k]=(x*A[j][k]-A[j][i]*A[i][k])/d;d=x}
return s*A.at(-1).at(-1)}
function top(L,m){const B=mul(tr(L),L);const q=(i,j)=>B[2*i][2*j];const d0=m*m+q(0,0),d1=L.length>=4?m*m+q(1,1):0n;
const f=L.length===2?d0:d0*d1-q(0,1)**2n-B[0][3]**2n;
const A=B.map((r,i)=>r.map((x,j)=>x+(i===j?m*m:0n)));
if(det(A)!==f*f)throw Error("square factor");return f}
const frob=A=>A.flat().reduce((s,x)=>s+x*x,0n);
let seed=17n;const r=()=>{seed=(seed*48271n)%2147483647n;return seed%41n-20n};let total=0;
const ok=x=>{if(!x)throw Error("comparison failed");total++};
for(let j=0;j<400;j++){
 const X=Z(4);for(let u=0;u<4;u+=2)for(let v=0;v<4;v+=2){
 const a=r(),b=r();X[u][v]=X[u+1][v+1]=a;X[u+1][v]=-b;X[u][v+1]=b;
 }
 const m=BigInt(2+j%13);const B=X.slice(0,2).map(row=>row.slice(0,2));const f=top(B,m);const g=top(X,m);
 ok(2n*(g-f*m*m)>=m*m*(frob(X)-frob(B)));
 let prior=f*m*m;
 for(let t=0n;t<=5n;t++){
   const Y=X.map((row,i)=>row.map((x,k)=>x*(i<2?1n:t)*(k<2?1n:t)));
   const at=top(Y,m);
   ok(at>=prior);prior=at;
   ok(2n*(at-f*m*m)>=m*m*(frob(Y)-frob(B)));
 }
}
console.log(total+" exact integer assertions");
