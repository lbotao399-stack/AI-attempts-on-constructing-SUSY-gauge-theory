import assert from "node:assert/strict";
let checks=0;
const ok=x=>{assert(x);checks++};
const pow=(a,b)=>a**BigInt(b);
const sum=xs=>xs.reduce((x,y)=>x+y,0n);
// Exact finite constructive Bernoulli convexification exponents,
// |P| expectation and cross-class Hölder on positive marked weights.
for(let n=1;n<=5;n++)for(let z=1;z<=50;z++){
 const D=7n, u=Array.from({length:n},(_,j)=>BigInt((z+11*j)%8));
 let W=0n,K=0n;
 for(let i=0;i<(1<<n);i++){
  const wl=u.reduce((x,v,j)=>x*((i>>j)&1?v:D-v),1n);
  const ct=BigInt(i.toString(2).replaceAll('0','').length);
  W+=wl;K+=wl*ct;
 }
 ok(W===pow(D,n));ok(K===sum(u)*pow(D,n-1));
}
for(let n=2;n<=4;n++)for(let z=1;z<=100;z++){
 const w=Array.from({length:5},(_,j)=>BigInt(1+(9*j+z)%6));
 const f=Array.from({length:n},(_,i)=>w.map((_,j)=>BigInt(1+(11*i+9*j+z)%8)));
 const left=sum(w.map((v,j)=>v*f.reduce((a,r)=>a*r[j],1n)));
 const right=f.reduce((v,r)=>v*sum(w.map((a,j)=>a*pow(r[j],n))),1n);
 ok(pow(left,n)<=right);
}
// Flag binomial factor and exponential domination.
// Enumerate a correlated flag law with simultaneous-event domination by
// the product of odds 1/4; all calculations scaled to integers.
for(let n=1;n<=7;n++){
 const W=Array.from({length:1<<n},(_,i)=>pow(3n,n-i.toString(2).replaceAll("0","").length)+(i===0?pow(4n,n):0n));
 for(let a=1;a<=8;a++){
  const actual=sum(W.map((w,i)=>w*pow(BigInt(a),i.toString(2).replaceAll("0","").length)));
  ok(actual===pow(BigInt(3+a),n)+pow(4n,n));
  ok(actual<=2n*pow(BigInt(3+a),n));
 }
}
// Quaternion rank/heat discussion is analytic. Verify exact discrete
// triangle/Cauchy ingredient for the loop bound on its native energy scale.
for(let n=1;n<=24;n++)for(let z=1;z<=90;z++){
 const xs=Array.from({length:n},(_,j)=>BigInt((z+18*j)%89));
 ok(sum(xs)**2n<=BigInt(n)*sum(xs.map(x=>x*x)));
}
console.log({exactChecks:checks});
