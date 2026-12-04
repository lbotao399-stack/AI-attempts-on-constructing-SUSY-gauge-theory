// Exact integer finite transfer tests; no physical trajectory input.
import assert from 'node:assert/strict';
let checks=0;
const check=(x)=>{assert(x);++checks};
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,a,k)=>s+a*B[k][j],0n)));
const tr=(A)=>A[0].map((_,j)=>A.map(r=>r[j]));
const wt=(A,W)=>A.reduce((s,r)=>s+r.reduce((t,a,j)=>t+a*a*W[j],0n),0n);
const diag=(d)=>d.map((x,i)=>d.map((_,j)=>i===j?x:0n));
const sub=(A,B)=>A.map((r,i)=>r.map((a,j)=>a-B[i][j]));
const equal=(A,B)=>sub(A,B).every(r=>r.every(x=>x===0n));
let seed=1289;
const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return BigInt(seed%11-5)};
for(let r=0;r<256;r++){
 const d=[2n,3n,5n,7n].map(x=>x+BigInt(r%3)),D=diag(d),W=d.map(x=>x*x);
 const X=d.map(()=>d.map(rand)),Y=d.map(()=>d.map(rand)),Q=d.map(()=>d.map(rand));
 const B=mul(D,Q),Bmod=mul(Q,D);
 check(equal(mul(mul(X,B),D),mul(mul(X,D),Bmod)));
 const gaps=[0,1,3,6],j=r%7;let forward=0n,adjoint=0n;
 // Gibbs integer weights for inverse temperature log 2, energies gaps.
 const w=gaps.map(e=>1n<<BigInt(6-e));
 for(let i=0;i<4;i++)for(let k=0;k<4;k++)if(gaps[i]-gaps[k]===-j){
 forward+=X[i][k]**2n*w[k];adjoint+=tr(X)[k][i]**2n*w[i];
 }
 check((forward<<BigInt(j))===adjoint);
 check(wt(X,W)===wt(X.map((row,i)=>row.map((x,k)=>((i+k)%2===0?x:-x))),W));
 // Product expansion with the involutive real-time step U=diag(1,-1,1,-1).
 const U=diag([1n,-1n,1n,-1n]),alpha=(A)=>mul(mul(U,A),U);
 const lhs=sub(alpha(mul(X,Y)),mul(X,Y));
 const rhs=sub(mul(alpha(X),sub(alpha(Y),Y)),mul(sub(X,alpha(X)),Y));
 check(equal(lhs,rhs));
}
for(let n=3;n<=60;n++){
 const w=[1n<<BigInt(n*n),1n<<BigInt(n*n-n),1n];
 const A=[[0n,0n,0n],[0n,0n,1n],[0n,1n,0n]];
 const B=[[0n,1n,0n],[1n,0n,0n],[0n,0n,0n]];
 const Z=w.reduce((a,b)=>a+b,0n),C=mul(A,B);
 check(wt(A,w)*(1n<<BigInt(n-1))<Z);
 check(wt(B,w)===w[0]+w[1]);
 check(wt(C,w)===w[0]&&2n*wt(C,w)>Z&&C[2][0]===1n);
}
console.log(checks," exact finite AP matrix and counterexample checks");
