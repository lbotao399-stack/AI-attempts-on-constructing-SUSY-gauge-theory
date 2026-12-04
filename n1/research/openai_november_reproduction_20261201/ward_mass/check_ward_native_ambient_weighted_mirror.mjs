import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero divisor');if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const add=([a,b],[c,d])=>q(a*d+c*b,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),sub=(a,[c,d])=>add(a,[-c,d]), div=([a,b],[c,d])=>q(a*d,b*c),abs=([a,b])=>[a<0n?-a:a,b],sum=a=>a.reduce(add,q(0));
const sq=a=>mul(a,a), le=(a,b)=>sub(a,b)[0]<=0n;
const dot=(a,b)=>sum(a.map((v,i)=>mul(v,b[i])));
const P=x=>mul(q(2),sub(mul(x[1],x[2]),mul(x[0],x[3])));
const D=x=>mul(q(-2),add(mul(x[4],x[1]),mul(x[5],x[0])));
const h=(x,j)=>q(x*j+(((x+j*j)*181)%33)-17);
let checks=0;
for(let s=2;s<50;s++)for(let n=3;n<12;n++){
 const orbits=Array.from({length:n},(_,i)=>{
  const a=q((s+i*i)%24+1),b=q((s*s+i)%16+1),w=add(a,b),t=div(sub(a,b),w);
  const p=Array.from({length:6},(_,j)=>h(s+i+2,j+1));
  const r=Array.from({length:6},(_,j)=>h(i-s-2,j+1));
  const e=p.map((v,j)=>div(add(v,r[j]),q(2))),o=p.map((v,j)=>div(sub(v,r[j]),q(2)));
  const f=e.map((v,j)=>add(v,mul(t,o[j])));
  for(let j=0;j<6;j++)assert.deepEqual(mul(w,f[j]),add(mul(a,p[j]),mul(b,r[j]))), checks++;
  const oldA=div(sum(p.map((v,j)=>mul(q(j+1),add(mul(a,abs(v)),mul(b,abs(r[j])))))),w);
  const newA=sum(f.map((v,j)=>mul(q(j+1),abs(v))));assert.ok(le(newA,oldA));checks++;
  return{a,b,w,t,p,r,e,o,f};
 });
 const W=sum(orbits.map(o=>o.w));
 const mean=g=>div(sum(orbits.map(o=>mul(o.w,g(o)))),W);
 const raw=g=>div(sum(orbits.map(o=>add(mul(o.a,g(o.p)),mul(o.b,g(o.r))))),W);
 const p=Array.from({length:6},(_,j)=>raw(x=>x[j]));
 const f=Array.from({length:6},(_,j)=>mean(o=>o.f[j]));
 assert.deepEqual(p,f);assert.deepEqual(P(p),P(f));assert.deepEqual(D(p),D(f));checks+=3;
 for(let j=0;j<6;j++)for(let k=0;k<6;k++){
  const d=sub(raw(x=>mul(x[j],x[k])), mean(o=>mul(o.f[j],o.f[k])));
  assert.deepEqual(d,mean(o=>mul(sub(q(1),sq(o.t)),mul(o.o[j],o.o[k]))));checks++;
 }
 for(let j=1;j<=8;j++){
  const v=Array.from({length:6},(_,i)=>q(((j*s+i*i)%13)-6));
  const T=mean(o=>sq(o.t)), M=mean(o=>sq(dot(v,o.o)));
  const d=sub(dot(v,p),mean(o=>dot(v,o.e)));
  assert.ok(le(sq(d),mul(T,M)));checks++;
 }
}
for(let N=2n;N<300n;N++){
 // Positive orbit weights (N+1,N-1) have exact imbalance t=1/N.
 const even=[1n,1n,0n,1n,-1n,0n].map(v=>q(v));
 const odd=[0n,0n,2n*N,0n,0n,0n].map(v=>q(v));
 const f=even.map((v,j)=>add(v,mul(q(1n,N),odd[j])));
 assert.deepEqual(P(even),q(-2));assert.deepEqual(P(f),q(2));
 assert.deepEqual(D(even),q(2));assert.deepEqual(D(f),q(2));checks+=4;
}
console.log(checks+' exact weighted-mirror identities');
