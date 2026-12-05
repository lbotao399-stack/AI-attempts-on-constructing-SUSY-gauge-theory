// Numerical independent alias diagnostics. Compact interacting control is not inferred.
import assert from 'node:assert/strict';
let checks=0,maxRatio=0;const pi=Math.PI,sq=x=>x*x;
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], d=x=>[Math.cos(x)-1,Math.sin(x)];
const V=[[-.12,.21,-.15,.26],[.22,0,-.46,.11],[.083,.1,-.02,0],[.5,0,0,0]];
for(const L of [3,9,27]){
 const H=(L-1)/2, R=Array.from({length:L},(_,j)=>j-H);
 const energy=k=>k.reduce((acc,x)=>acc+4*sq(Math.sin(x/2)),0);
 const w=(u,k)=>k===0?1:sq(Math.sin(u/2)/(L*Math.sin(k/2)));
 let K=0;
 for(const a of R)for(const b of R)for(const c of R)if(a||b||c) K+=1/(L*L*energy([a,b,c].map(x=>2*pi*x/L)));
 for(const q of V){
  for(const u of q){
   let mass=0;
   for(const r of R){
    let k=(u+2*pi*r)/L; mass+=w(u,k);
    let s=[0,0];for(let i=0;i<L;i++){s[0]+=Math.cos(i*k);s[1]+=Math.sin(i*k);}
    let v=mul(s,d(k)),h=d(u);
    assert(Math.hypot(v[0]-h[0],v[1]-h[1])<1e-12);checks++;
   }
   assert(Math.abs(mass-1)<1e-12);checks++;
  }
  let D=[0,0,0,0];
  for(const a of R)for(const b of R)for(const c of R)for(const d of R){
    if(!(a||b||c||d))continue;
    const ks=[a,b,c,d].map((r,i)=>(q[i]+2*pi*r)/L), g=1/(L*L*energy(ks));
    D=D.map((p,i)=>p+g*w(q[i],ks[i]));
  }
  for(const e of D){const r=Math.abs(e-K)/(q.reduce((a,b)=>a+b*b,0)*(1+Math.log(L)));assert(r<0.1);maxRatio=Math.max(maxRatio,r);checks++;}
 }
}
console.log({checks,maxRatio});
