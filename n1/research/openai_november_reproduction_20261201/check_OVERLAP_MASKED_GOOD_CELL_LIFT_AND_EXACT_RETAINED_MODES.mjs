
"use strict";
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero divisor");const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]};
const add=(a,b)=>F(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),
  div=(a,b)=>F(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>F(i===j?1:0)));
const A=(a,b)=>a.map((r,i)=>r.map((v,j)=>add(v,b[i][j]))),S=(a,b)=>a.map((r,i)=>r.map((v,j)=>sub(v,b[i][j]))),K=(a,s)=>a.map(r=>r.map(x=>mul(x,s)));
const T=a=>a[0].map((_,j)=>a.map(r=>r[j])),P=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((sum,x,k)=>add(sum,mul(x,b[k][j])),F(0))));
const E=(a,b)=>a.every((r,i)=>r.every((v,j)=>eq(v,b[i][j])));
const ac=(a,b)=>A(P(a,b),P(b,a));
function inverse(M){
 const n=M.length,B=M.map((r,i)=>r.concat(I(n)[i]));
 for(let i=0;i<n;i++){
  let j=i;while(j<n&&B[j][i][0]===0n)j++;
  if(j===n)throw Error("bad fixture singular lift");
  [B[j],B[i]]=[B[i],B[j]];
  const d=B[i][i];B[i]=B[i].map(v=>div(v,d));
  for(let k=0;k<n;k++)if(k!==i){const h=B[k][i];B[k]=B[k].map((v,t)=>sub(v,mul(h,B[i][t])))}
 }
 return B.map(r=>r.slice(n))
}

const zmat=(m,n)=>Array.from({length:m},()=>Array.from({length:n},()=>F(0)));
const n=8,nn=1<<n,pc=x=>{let a=0;for(;x;x&=x-1)a++;return a};
const bit=(m,j)=>(m>>j)&1;
const sign=(a,b)=>{let s=0;for(let i=0;i<n;i++)if(bit(a,i))s^=pc(b&((1<<i)-1))&1;return s?-1:1};
const z=()=>Array.from({length:nn},()=>F(0)),one=()=>{let x=z();x[0]=F(1);return x};
function prod(a,b){
 const c=z();for(let i=0;i<nn;i++)if(a[i][0])for(let j=0;j<nn;j++)if(b[j][0]&&!(i&j))c[i|j]=add(c[i|j],mul(F(sign(i,j)),mul(a[i],b[j])));
 return c
}
function exp(M){
 const x=z(),d=M.length;let q=one(),s=one();
 for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)x[(1<<i)|(1<<j)]=M[i][j];
 for(let k=1;k<=d/2;k++){q=prod(q,x).map(v=>div(v,F(k)));s=s.map((v,i)=>add(v,q[i]))}
 return s;
}
let checks=0;const ck=(x,msg)=>{if(!x)throw Error(msg);checks++};
for(let seed=0;seed<32;seed++){
 const A=zmat(6,6), B=zmat(6,2),H=[[F(0),F(seed+1,3)],[F(-seed-1,3),F(0)]];
 // order kept bad 0,1; true retained good 2,3; physical source 4,5; hidden good 6,7
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){A[i][j]=F((seed+7*i+11*j)%13-6,5);A[j][i]=neg(A[i][j])}
 for(let i=0;i<6;i++)for(let j=0;j<2;j++)B[i][j]=F((seed+5*i+7*j)%11-5,7);
 const full=A.map((r,i)=>r.concat(B[i])).concat(T(B).map((r,i)=>r.map(neg).concat(H[i])));
 const Z=exp(full), hh=3<<6, S=A.map((r,i)=>r.map((x,j)=>add(x,P(P(B,inverse(H)),T(B))[i][j]))), W=exp(S);
 for(let i=0;i<1<<6;i++)ck(eq(Z[i|hh],mul(H[0][1],W[i])),"literal raw bad+mixed original source coefficient");
 ck(H[0][1][0]>0n && W[0][0]===1n,"actual hard Pf scalar retained, no coarse vacuum division");
}
globalThis.maskChecks=checks;
console.log(globalThis.maskChecks);
