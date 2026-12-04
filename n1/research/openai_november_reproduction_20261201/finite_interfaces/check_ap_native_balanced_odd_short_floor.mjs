// Exact physical-matrix analogues of the signed AP balanced local odd mark.
import assert from 'node:assert/strict';
const tr=A=>A.reduce((s,r,i)=>s+r[i],0n);
const T=A=>A.map((r,i)=>r.map((_,j)=>A[j][i]));
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>v+B[i][j]));
const scale=(x,A)=>A.map(r=>r.map(v=>x*v));
const eq=(A,B)=>A.every((r,i)=>r.every((v,j)=>v===B[i][j]));
const det=A=>A.length===0?1n:A[0].reduce((s,x,j)=>s+x*(j%2?-1n:1n)*det(A.slice(1).map(r=>r.filter((_,k)=>j!==k))),0n);
const adj=A=>A.map((r,i)=>r.map((_,j)=>((i+j)%2?-1n:1n)*det(A.filter((_,k)=>k!==j).map(r=>r.filter((_,k)=>k!==i)))));
const pow=(A,n)=>{let P=I(A.length);while(n--)P=mul(P,A);return P};
const U=[[0n,0n,1n,0n],[0n,0n,0n,1n],[1n,0n,0n,0n],[0n,1n,0n,0n]];
let seed=47,nc=0;const r=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return BigInt((seed>>>12)%17-8)};
const gram=()=>{const g=[[r(),r()],[r(),r()]];return add(I(2),mul(T(g),g));};
const block=(a,b)=>Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i<2&&j<2?a[i][j]:i>=2&&j>=2?b[i-2][j-2]:0n));
const ck=b=>{assert(b);nc++};
let nnon=0;
for(let k=0;k<150;k++){
 const p=gram(),K=block(p,p),F=block(gram(),gram()),H=mul(F,mul(K,F)),d=det(F);
 const D=mul(adj(F),mul(U,F)),A=add(D,T(D));
 ck(eq(mul(K,U),mul(U,K)));
 ck(eq(mul(D,D),scale(d*d,I(4))));
 ck(eq(mul(T(D),H),mul(H,D)));
 ck(eq(mul(T(D),mul(H,D)),scale(d*d,H)));
 if(!eq(D,T(D)))nnon++;
 for(let N=3;N<=12;N++){
  const Q=pow(H,N-1),Y=mul(Q,H),Z=tr(Y);
  const a=tr(mul(Q,mul(T(D),mul(H,A))));
  ck(a===tr(mul(Y,add(scale(d*d,I(4)),mul(D,T(D))))));
  ck(a>=Z*d*d);
  const y=tr(mul(Q,mul(A,mul(H,A))));
  ck(y>=Z*d*d);ck(a*a<=Z*d*d*y);
  const c0=tr(mul(Y,mul(A,A)));
  const c2=tr(mul(pow(H,N-2),mul(A,mul(mul(H,H),A))));
  ck(c0*c2>=y*y);
 }
}
ck(nnon>=145);
console.log(nc+" exact AP overlap, odd involution, nonnormal and clock checks");
