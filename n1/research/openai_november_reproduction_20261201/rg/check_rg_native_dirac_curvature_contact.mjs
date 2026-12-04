// Quaternion-color and 4-generator real Clifford checks of the native Wilson square.
import assert from 'node:assert/strict';
let checks=0; const ck=x=>{assert(x);checks++};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
const sc=(A,s)=>A.map(r=>r.map(x=>x*s));
const sub=(A,B)=>add(A,sc(B,-1n));
const m=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((v,x,i)=>v+x*B[i][j],0n)));
const com=(A,B)=>sub(m(A,B),m(B,A));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const swap=(i,j)=>{const A=I(3);A[i][i]=0n;A[j][j]=0n;A[i][j]=1n;A[j][i]=1n;return A;};
const tens=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(x=>s.map(y=>x*y))));
const gamma=Array.from({length:4},(_,g)=>I(16).map((r,i)=>r.map((_,j)=>i===(j^(1<<g))?((j&((1<<g)-1)).toString(2).split("1").length%2===1?1n:-1n):0n)));
for(let i=0;i<4;i++)for(let j=0;j<4;j++)ck(eq(add(m(gamma[i],gamma[j]),m(gamma[j],gamma[i])),sc(I(16),i===j?2n:0n)));
const eps=7;
for(let t=0;t<eps;t++){
 const U=[swap(0,1),swap(0,2),m(swap(1,2),swap(0,1)),m(swap(0,1),swap(0,2))].map((A,i)=>A.map((r,j)=>r.map(x=>(t>>((i+j)%3))&1?-x:x)));
 const Z=sc(I(3),0n), ID=I(3), W=U.map(A=>sub(sc(ID,2n),add(A,tr(A)))), P=U.map(A=>sub(A,tr(A)));
 for(let i=0;i<4;i++){
  ck(eq(com(W[i],P[i]),Z));
  ck(eq(sc(m(P[i],P[i]),-1n),sub(sc(W[i],4n),m(W[i],W[i]))));
  const B=sub(ID,U[i]);
  ck(eq(m(tr(B),B),W[i]));
  for(let j=0;j<4;j++)if(j!==i)ck(eq(m(W[i],W[j]),add(m(m(tr(B),W[j]),B),m(tr(B),com(B,W[j])))));
 }
 const Wt=W.reduce(add,Z), K=P.map((A,i)=>tens(gamma[i],A)).reduce(add,sc(I(48),0n));
 let F=tens(I(16),sub(sc(Wt,4n),W.map(A=>m(A,A)).reduce(add,Z)));
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)F=sub(F,tens(m(gamma[i],gamma[j]),com(P[i],P[j])));
 ck(eq(sc(m(K,K),-1n),F));
 for(const mass2 of [-1n,0n,1n]){
  const S=tens(I(16),add(Wt,sc(ID,mass2))),D=add(S,K),DS=sub(S,K);
  const un=sub(m(S,S),m(K,K));
  ck(eq(m(DS,D),add(un,com(S,K))));
  ck(eq(m(D,DS),sub(un,com(S,K))));
 }
}
console.log(checks+' exact noncommuting transport and full Wilson-square identities');
