#!/usr/bin/env node
"use strict";
// Exact rational fixtures of the actual scalar inequalities. Not a lattice moment measurement.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("den0");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),abs=a=>a[0]<0n?neg(a):a,le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],P=(a,n)=>{let z=Q(1);for(let i=0;i<n;i++)z=mul(z,a);return z;};
const I=Q(1),Z=Q(0),sum=a=>a.reduce(add,Z),choose=(m,j)=>{let z=1n;for(let i=1;i<=j;i++)z=z*BigInt(m+1-i)/BigInt(i);return z;};
let seed=20261228n,count=0;
function rand(n){seed=(1103515245n*seed+12345n)%2147483648n;return Number(seed%BigInt(n))}
function rndQ(n=12){return Q(rand(2*n+1)-n,1+rand(n))}
function check(v){if(!v)throw Error("FAIL "+count);count++}
function b2(B,m){return mul(P(B,2),Q(BigInt(2*m)**BigInt(2*m),BigInt(2*m+1)**BigInt(2*m+1)))}
function withinBplusTail(error,tail,bsq){let d=sub(abs(error),tail);return le(d,Z)||le(P(d,2),bsq)}
function poly(x,B,m){return sum(Array.from({length:m},(_,i)=>{let j=i+1;return mul(Q((j%2?1n:-1n)*choose(m,j)),div(P(x,2*j+1),P(B,2*j)))}))}
for(let m=1;m<=16;m++)for(let j=0;j<60;j++){
 let B=abs(rndQ());if(eq(B,Z))B=I;let x=mul(B,Q(rand(61)-30,10));
 let residual=sub(x,poly(x,B,m)),fact=mul(x,P(sub(I,P(div(x,B),2)),m));
 check(eq(residual,fact));
 let tail=div(P(x,2*m+2),P(B,2*m+1));
 check(withinBplusTail(residual,tail,b2(B,m)));
 if(le(abs(x),B))check(le(P(residual,2),b2(B,m)));
}
for(let trial=0;trial<300;trial++){
 let x=Array.from({length:6},()=>rndQ()),w=Array.from({length:6},()=>Q(1+rand(9))),W=sum(w);w=w.map(a=>div(a,W));
 let M=k=>sum(x.map((t,i)=>mul(w[i],P(t,k)))),mu=M(1),M2=M(2),M3=M(3),M4=M(4);
 check(le(P(mu,2),M2));check(le(P(sub(M3,mul(mu,M2)),2),mul(sub(M2,P(mu,2)),sub(M4,P(M2,2)))));
 if(!eq(M4,Z)){
  let center=div(mul(M2,M3),M4),r2=div(mul(sub(M4,P(M2,2)),sub(mul(M2,M4),P(M3,2))),P(M4,2));
  check(le(P(sub(mu,center),2),r2));
  if(!le(P(M3,2),mul(M2,sub(M4,P(M2,2)))))check(mul(mu,M3)[0]>0n);
 }else check(eq(mu,Z));
 let m=1+rand(8),B=abs(rndQ());if(eq(B,Z))B=I;
 let estimate=sum(Array.from({length:m},(_,i)=>{let j=i+1;return mul(Q((j%2?1n:-1n)*choose(m,j)),div(M(2*j+1),P(B,2*j)))}));
 check(withinBplusTail(sub(mu,estimate),div(M(2*m+2),P(B,2*m+1)),b2(B,m)));
}
// Reflection/translation geometry: use integer half-epsilon units, plane at 0.
for(let n=1;n<=16;n++)for(let i=0;i<=n;i++)for(let j=0;j<=n;j++){
 let negcenters=Array.from({length:i},(_,k)=>-(2*(i-1-k)+1));
 let poscenters=Array.from({length:j},(_,k)=>2*k+1);
 let translated=negcenters.concat(poscenters).map(x=>x+2*i);
 check(translated.every((x,k)=>x===2*k+1));
}
console.log("PASS",count,"exact rational/geometry fixtures; no measured lattice moments.");
