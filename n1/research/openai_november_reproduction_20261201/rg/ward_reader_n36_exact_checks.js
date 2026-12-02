"use strict";
const assert=require("node:assert/strict");
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
const sg=[1n,1n,-1n,-1n], gam=a=>a.map((x,i)=>x*sg[i]);
let n=0;
for(let k=0n;k<540n;k++){
 const f=j=>(k*(9n+j)+13n*j*j+5n*k*k*j)%43n-21n;
 const v=(i)=>[0n,1n,2n,3n].map(j=>f(j+i));
 const x=v(1n),d=v(5n),r=v(9n);
 const G=-dot(x,d),A=dot(x,gam(d)),B=z=>z.map((a,i)=>a*(G+A*sg[i])),y=gam(x);
 assert(dot(B(d),y)===0n); n++;
 assert(dot(B(d),r)===dot(B(d),r.map((z,i)=>z+7n*y[i])));n++;
 assert(dot(y,B(y))===dot(x,B(x)));n++;
}
const fact=n=>{let r=1n;for(let j=2n;j<=n;j++)r*=j;return r;};
const x=28669n,d=1000n,k=97n;
const en=28669n,ed=8000n,t=25n, base=ed**t*fact(t);
let ex=0n;for(let i=0n;i<=t;i++)ex+=en**i*ed**(t-i)*(fact(t)/fact(i));
assert(ex>36n*base); n++;
const top=(6n*36n**4n)*x**k*(98n*d);
const bot=36n**8n*d**k*fact(k)*(98n*d-x);
assert(top*10n**17n<13n*bot);n++;
const rank=97n*98n*195n/6n;
assert(rank===308945n && rank**23328n>10n**128000n);n++;
console.log(n+" exact reader and finite-cutoff checks");
