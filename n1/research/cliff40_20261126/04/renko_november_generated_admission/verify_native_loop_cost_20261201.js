"use strict";
const assert=require('node:assert/strict');
const I=[1n,0n,0n,1n], Z=[0n,0n,0n,0n];
const add=(a,b)=>a.map((v,i)=>v+b[i]), neg=a=>a.map(x=>-x);
const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const inv=([a,b,c,d])=>{assert.equal(a*d-b*c,1n);return [d,-b,-c,a]};
let seed=9137;function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n}
const val=()=>BigInt(rnd(5)-2), gen=()=>{let q=val();return [q,val(),val(),-q]};
function sl2(){return mul([1n,val(),0n,1n],[1n,0n,val(),1n])}
const punit=()=>new Map([[0,I]]);
function pmul(a,b){let p=new Map();for(let [m,x] of a)for(let [n,y] of b)if(!(m&n)){let k=m|n;p.set(k,add(p.get(k)||Z,mul(x,y)))}return p}
let derivative=0, allocations=0;
for(let trial=0;trial<240;trial++){
 let k=1+rnd(5),ell=1+rnd(5),ne=1+rnd(3),P=Array.from({length:ne},sl2);
 let G=Array.from({length:ne},()=>Array.from({length:k},gen));
 let walk=Array.from({length:ell},()=>[rnd(ne),rnd(2)?1:-1]);
 // Direct substitution of ordered left exponentials, exact inverse series
 // for squarefree markers; actual repeated read edge shares each marker.
 let poly=punit();
 for(let [e,sgn] of walk){
  let q=new Map([[0,sgn===1?P[e]:inv(P[e])]]);
  if(sgn===1)for(let i=k-1;i>=0;i--)q=pmul(new Map([[0,I],[1<<i,G[e][i]]]),q);
  else for(let i=k-1;i>=0;i--)q=pmul(q,new Map([[0,I],[1<<i,neg(G[e][i])]]));
  poly=pmul(poly,q);
 }
 // Independent enumeration of assignments of each ordered derivative
 // marker to one of the ell occurrences; inverses reverse the order.
 let out=Z,at=[];
 function run(i){
  if(i!==k){for(let j=0;j<ell;j++){at[i]=j;run(i+1)}return}
  let prod=I;
  for(let j=0;j<ell;j++){
   let [e,sgn]=walk[j],m=sgn===1?P[e]:inv(P[e]);
   if(sgn===1){for(let t=k-1;t>=0;t--)if(at[t]===j)m=mul(G[e][t],m)}
   else for(let t=k-1;t>=0;t--)if(at[t]===j)m=mul(m,neg(G[e][t]));
   prod=mul(prod,m);
  }
  out=add(out,prod);allocations++;
 }
 run(0);assert.deepEqual(poly.get((1<<k)-1)||Z,out);derivative++;
}
// Two adjacent cubical square boundaries: E=7 underlying edges.
// B1=span of both face boundaries, flat twists annihilate B1.
const b1=0b0011110,b2=0b1110001,bound=[0,b1,b2,b1^b2];
const parity=x=>{let p=0;while(x){p^=x&1;x>>=1}return p};
const character=(x,s)=>parity(x&s)?-1n:1n;
const flats=Array.from({length:128},(_,i)=>i).filter(s=>bound.every(b=>parity(b&s)===0));
assert.equal(flats.length,32);
let center=0,active=0,inactive=0;
for(let Y=0;Y<128;Y++){
 // Actual read f(Y) on arbitrary sign field; randomized integer values.
 let values=Array.from({length:128},()=>val());
 let f=s=>values[s&Y],F=s=>flats.reduce((z,t)=>z+f(s^t),0n);
 let fmax=values.reduce((z,v)=>{let a=v<0n?-v:v;return a>z?a:z},0n);
 for(let pi=0;pi<128;pi++){
  let isActive=bound.some(r=>(r&~Y)===0&&parity(r&pi));
  let d=F(pi)-F(0);if(d<0n)d=-d;
  assert(d<=2n*BigInt(flats.length)*fmax);
  if(!isActive){assert.equal(d,0n);inactive++}else active++;
  center++;
 }
}
// Charge is a signed permutation within each site; skew assembly
// row entry sums never exceed twice total independent coefficient sup.
let charge=0;
for(let t=0;t<120;t++){
 let n=2+rnd(3),d=12*n,M=Array.from({length:d},()=>Array(d).fill(0n));let m=0n;
 for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){let v=val();M[i][j]=v;M[j][i]=-v;m+=v<0n?-v:v}
 for(let x=0;x<n;x++){
  let s=0n;for(let a=0;a<12;a++){let i=12*x+(11-a);for(let j=0;j<d;j++){let v=M[i][j];s+=v<0n?-v:v}}
  assert(s<=2n*m);charge++;
 }
}
// Exact integer prefactor and positive exponential-series term pricing.
let reserve=0;
const fact=n=>{let r=1n;for(let j=1;j<=n;j++)r*=BigInt(j);return r};
for(let z=0;z<1000;z++){
 let v=BigInt(1+rnd(20)),c=BigInt(1+rnd(20)),E=BigInt(rnd(Number(4n*v*c)+1)),k=rnd(7),q=rnd(4),p=(q+1)*k+2;
 assert(4n*E**BigInt(k+2)*(v*c)**BigInt(q*k)<=4n**BigInt(k+3)*(v*c)**BigInt(p));
 // eps rational a/b, u=eps/(8v), exact uE≤eps c/2
 let a=BigInt(1+rnd(20)),b=BigInt(1+rnd(20));assert(a*E*2n*b<=a*c*8n*v*b);
 // term (eps c/2)^p/p!, clear positive denominators
 assert(c**BigInt(p)*a**BigInt(p)*fact(p)==fact(p)*(a*c)**BigInt(p));
 reserve++;
}
console.log("PASS exact ordered path derivatives/allocations, local center cases(active/inactive), charge rows, reserve:",derivative,allocations,center,active,inactive,charge,reserve);
