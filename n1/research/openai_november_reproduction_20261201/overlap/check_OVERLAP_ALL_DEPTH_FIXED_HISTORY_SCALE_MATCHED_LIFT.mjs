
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
const two=F(2),three=F(3),half=F(1,2);
const gram=a=>P(T(a),a);
const rot=t=>{t=BigInt(t);return [[F(25n-t*t,25n+t*t),F(-10n*t,25n+t*t)],[F(10n*t,25n+t*t),F(25n-t*t,25n+t*t)]]};
const D=t=>K(A(I(2),rot(t)),half);
const block=(a,b)=>[...a.map(r=>r.concat([F(0),F(0)])),...b.map(r=>[F(0),F(0)].concat(r))];
const gam2=[[F(1),F(0)],[F(0),F(-1)]],gf=block(gam2,gam2);
const Q=I(2).map(r=>r.map(x=>mul(x,F(3,5))).concat(r.map(x=>mul(x,F(4,5)))));
let checks=0; function ck(v,msg){if(!v)throw Error(msg);checks++}
ck(E(P(Q,T(Q)),I(2)), "exact charge-compatible coisometry");
ck(E(P(Q,gf),P(gam2,Q)), "exact intertwinement");
let L=1n,v=F(0);
for(let j=1;j<=12;j++){
 L*=3n;v=div(add(F(1),v),three);
 ck(eq(v,F(L-1n,2n*L)),"true Gaussian covariance composition");
 let p=div(F(1),v),q=div(p,F(L));
 ck(eq(q,F(2n,L-1n)),"true fine lift coefficient");
 ck(eq(div(mul(two,add(F(1),q)),p),F(L+1n,L)),"direct GW coefficient");
 if(j>5)continue;
 for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++){
  if(a===0&&b===0)continue;
  const d=block(D(a),D(b));
  ck(E(ac(d,gf),K(P(P(d,gf),d),two)),"fine Ginsparg Wilson");
  ck(E(T(d),P(P(gf,d),gf)),"fine gamma-hermiticity");
  const Lm=A(d,K(gram(Q),q)),G=inverse(Lm);
  ck(E(P(Lm,G),I(4))&&E(P(G,Lm),I(4)),"noncommuting full lifted inverse");
  const R=K(P(P(Q,G),T(Q)),q), V=S(I(2),R);
  const Rhs=A(K(P(P(V,gam2),V),mul(two,q)),K(P(P(R,gam2),R),two));
  ck(E(ac(R,gam2),Rhs),"exact q-weighted inverse anticommutator");
  const C=K(V,p);
  ck(E(ac(C,gam2),K(P(P(C,gam2),C),F(L+1n,L))),"coarse Ginsparg Wilson");
  ck(E(T(C),P(P(gam2,C),gam2)),"exact coarse gamma-hermiticity");
  ck(E(A(C,T(C)),K(gram(C),F(L+1n,L))),"coarse positive real part");
 }
}
globalThis.depthChecks=checks;

console.log(globalThis.depthChecks);
