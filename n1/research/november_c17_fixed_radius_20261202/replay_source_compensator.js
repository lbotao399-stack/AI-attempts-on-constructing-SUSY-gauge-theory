"use strict";
const assert=(p,m)=>{if(!p)throw new Error(m);};
const vec=[]; for(const a of [-1,0,1])for(const b of [-1,0,1])for(const c of [-1,0,1])for(const d of [-1,0,1])vec.push([a,b,c,d]);
const cmb=n=>n*(n-1)/2;
let maxS2=0, sumS2=0, sqS2=0, psq=0;
const points=new Set();
for(const u of vec) for(const v of vec) {
 const y=u.map((ui,i)=>3*ui+v[i]),w=y.map(Math.abs),p=u.filter(Boolean).length,q=v.filter(Boolean).length,k=u.filter((ui,i)=>ui&&v[i]).length;
 let direct=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)direct+=w[i]*w[j];
 const s=9*cmb(p)+cmb(q)+3*(p*q-k)+direct;
 assert(y.every(i=>Math.abs(i)<=4),"centered cube");
 maxS2=Math.max(s,maxS2);sumS2+=s;sqS2+=s*s;psq+=p*p;points.add(y.join(","));
}
assert(points.size===6561&&maxS2===192&&sumS2===474336&&sqS2===45124224,"signed geometry budgets");
assert(sqS2<4*6561*42**2&&psq===8*6561,"row RMS");
const pms=x=>x.length===0?[[]]:x.flatMap((a,i)=>pms(x.filter((_,j)=>i!==j)).map(u=>[a,...u]));
const inv=x=>x.reduce((s,v,i)=>s+x.slice(i+1).filter(w=>v>w).length,0);
let num=0;
for(let p=0;p<=4;p++) {
 const lst=pms(Array.from({length:p},(_,i)=>i)),sum=lst.reduce((s,w)=>s+inv(w)**2,0);
 const ends=vec.filter(v=>v.filter(Boolean).length===p).length;
 num+=ends*sum*(24/lst.length);
}
assert(num===7008&&num/(24*81*18)===146/729,"averaged contact Kendall squares");
// Gaussian interpolation scalar check for contact on each eigendirection.
for(let k=0;k<=100;k++)for(let j=0;j<=100;j++) {
 // Denominator 9*10000. Only integer arithmetic is needed.
 const d=30000+(100-j)*(100-k);
 assert(d>=30000&&d<=40000,"positive top covariance");
 assert(d+100*k===40000+j*(k-100),"collapsed contact");
}
// Single-edge rational family from PR #290: sin(theta)/486 is first order.
for(const n of [2n,4n,11n,64n,1000n,100000n]){
 const a=n*n-1n,b=2n*n,d=n*n+1n;
 assert(a*a+b*b===d*d,"unit quaternion");
 const c=a*a-b*b,s=2n*a*b,den=d*d;
 assert(c*c+s*s===den*den&&s!==0n,"lost linear coefficient");
 // At n>=2, its ratio to the fundamental plaquette-chord upper bound 4n/d is >=3/5.
 assert(5n*(n*n-1n)>=3n*d,"linear lower rate");
}
console.log({centeredEndpoints:points.size,swapMax:maxS2/2,swapRMS:Math.sqrt(sqS2/(4*6561)),contact: "146/729"});
