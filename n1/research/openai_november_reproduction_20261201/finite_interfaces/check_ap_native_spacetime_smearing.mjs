// Exact finite cyclic clock counts and rational collar/filter kernel inequalities.
import assert from 'node:assert/strict';
let ncheck=0;
const ck=x=>{assert(x);ncheck++};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const F=(a,b=1n)=>{const d=gcd(a,b);return [a/d,b/d]};
const add=([a,b],[c,d])=>F(a*d+b*c,b*d);
const le=([a,b],[c,d])=>a*d<=b*c;
for(let N=3;N<=90;N++){
 const counts=Array(1+Math.floor(N/2)).fill(0);
 for(let j=0;j<N;j++)counts[Math.min(j,N-j)]++;
 ck(counts[0]===1&&counts.slice(1).every(c=>c<=2));
 for(let d=0;d<=N;d++){
  const n=counts.slice(0,d+1).reduce((a,b)=>a+b,0);
  ck(n<=1+2*d);
 }
 for(let u=1n;u<=22n;u++)for(let v=1n;v<=14n;v++){
  let s=F(1n);
  for(let j=1;j<counts.length;j++){
   const q=v*BigInt(j), w=BigInt(counts[j]);
   s=add(s,u>=q?F(w):F(w*u*u,q*q));
  }
  ck(le(s,F(v+6n*u,v)));
 }
}
// Product-cell weight counting with three times and variable weights.
for(let N=4;N<=16;N++)for(let d=0;d<=N;d++){
 let union=0n;
 const W=[0,1,2].map(i=>Array.from({length:N},(_,j)=>BigInt((3*i+7*j)%13+1)));
 for(let a=0;a<N;a++)for(let b=0;b<N;b++)for(let c=0;c<N;c++){
  const x=[a,b,c];
  const coll=[[0,1],[0,2],[1,2]].some(([i,j])=>{const e=Math.abs(x[i]-x[j]);return Math.min(e,N-e)<=d});
  if(coll)union+=W[0][a]*W[1][b]*W[2][c];
 }
 ck(union<=3n*BigInt(1+2*d)*BigInt(N)**2n*13n**3n);
}
console.log(ncheck+' exact cyclic clock-grid, collision and rational filter-sum checks');