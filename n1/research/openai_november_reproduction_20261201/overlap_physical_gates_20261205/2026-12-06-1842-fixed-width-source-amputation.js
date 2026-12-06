"use strict";
const assert=require("node:assert/strict");
const p=1009; const mod=x=>((x%p)+p)%p;let seed=78;
const rnd=()=> (seed=(seed*48271)%2147483647)%p;
const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const shape=(n,m)=>Array.from({length:n},()=>Array.from({length:m},rnd));
const tr=A=>A[0].map((_,i)=>A.map(x=>x[i]));
const scale=(a,A)=>A.map(r=>r.map(x=>mod(a*x)));
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>mod(x+B[i][j])));
const sub=(A,B)=>add(A,scale(-1,B));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,x,i)=>s+x*B[i][j],0))));
const chain=(A,...B)=>B.reduce(mul,A);
function power(x,n){let a=1;while(n){if(n&1)a=mod(a*x);x=mod(x*x);n>>=1;}return a;}
function inv(A){
 const n=A.length,B=A.map((r,i)=>[...r,...id(n)[i]]);
 for(let j=0;j<n;j++){
  let k=j;while(k<n&&B[k][j]===0)k++; if(k===n)return null;
  [B[j],B[k]]=[B[k],B[j]];
  const z=power(B[j][j],p-2);B[j]=B[j].map(x=>mod(x*z));
  for(let i=0;i<n;i++)if(i!==j){const z=B[i][j];B[i]=B[i].map((x,k)=>mod(x-z*B[j][k]));}
 }
 return B.map(r=>r.slice(n));
}
let count=0,fixtures=0;
while(fixtures<1000){
 const D0=shape(4,4),D=shape(4,4),Q=shape(2,4),Q0=shape(2,4),c=rnd()||1,a=rnd()||1;
 const S0=inv(D0),S=inv(D); if(!S0||!S)continue;
 const delta=sub(D,D0),dQ=sub(Q,Q0),tau=mod(a*power(c,p-2));
 const A0=add(D0,scale(tau,mul(tr(Q0),Q0))),AI=inv(A0);
 const Y0=chain(Q0,S0,tr(Q0)),Y=chain(Q,S,tr(Q));
 const G0=add(scale(c,id(2)),scale(a,Y0)),G=add(scale(c,id(2)),scale(a,Y));
 const F0=inv(G0),F=inv(G); if(!AI||!F0||!F)continue;
 const L=sub(dQ,chain(Q0,S0,delta)),R=sub(tr(dQ),chain(delta,S0,tr(Q0)));
 const rhs=sub(add(add(chain(L,S,R),chain(dQ,S0,tr(Q0))),chain(Q0,S0,tr(dQ))),chain(Q0,S0,delta,S0,tr(Q0)));
 assert.deepEqual(sub(Y,Y0),rhs);
 assert.deepEqual(chain(F0,Q0,S0),scale(power(c,p-2),mul(Q0,AI)));
 assert.deepEqual(chain(S0,tr(Q0),F0),scale(power(c,p-2),mul(AI,tr(Q0))));
 const E=chain(F0,sub(G,G0),F0);
 assert.deepEqual(sub(F,F0),add(scale(-1,E),chain(E,G0,F,G0,E)));
 fixtures++;count+=4;
}
console.log(fixtures+" finite-field fixtures; "+count+" matrix identities passed");
