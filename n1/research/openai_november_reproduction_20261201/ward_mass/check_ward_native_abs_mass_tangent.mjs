import assert from 'node:assert/strict';
// All assertions are exact reductions of rational expressions over a fixed prime.
// Fixtures use integer weights, and native absolute values are taken before reduction.
const p=1000003, mod=x=>((x%p)+p)%p;
function inv(x) {let a=mod(x), b=1, n=p-2; if (!a) throw Error('zero denominator'); while(n) {if(n%2)b=mod(b*a);a=mod(a*a);n=Math.floor(n/2)}return b}
const div=(x,y)=>mod(mod(x)*inv(y)), sum=x=>mod(x.reduce((a,b)=>a+b,0));
let count=0;const eq=(x,y)=>{assert.equal(mod(x),mod(y));count++};
let seed=73317;const rnd=n=>{seed=(48271*seed)%2147483647;return seed%n};
const dot=(a,b)=>sum(a.map((v,i)=>v*b[i]));
const lam=[1,2];
for(let k=0;k<128;k++){
 const n=8, w=Array.from({length:n},()=>1+rnd(10));
 const F=Array.from({length:n},()=>[rnd(13)-6,rnd(13)-6]);
 if(k%2===0)F[0][0]=0;
 for(const x of F) if(!x[0]&&!x[1])x[1]=1;
 const Fp=Array.from({length:n},()=>[rnd(7)-3,rnd(7)-3]);
 const pi=Array.from({length:n},()=>rnd(11)-5);
 const A=F.map(x=>x.reduce((s,v,j)=>s+lam[j]*Math.abs(v),0));
 const Apr=F.map((x,i)=>x.reduce((s,v,j)=>s+lam[j]*(v?Math.sign(v)*Fp[i][j]:Math.abs(Fp[i][j])),0));
 const den=dot(w,A), denp=dot(w,Apr), wt=w.map((v,i)=>v*A[i]);
 const E=v=>div(dot(wt,v),den), cen=v=>{const m=E(v);return v.map(y=>mod(y-m))};
 const cov=(f,g)=>E(f.map((v,i)=>mod(v*cen(g)[i])));
 const x=[0,1].map(j=>div(dot(w,F.map(v=>v[j])),den));
 const z=[x[1],x[0]], Q=mod(x[0]*x[1]);
 const rp=F.map(v=>dot(v,z)), f=rp.map((v,i)=>div(v,A[i]));
 const fp=Fp.map(v=>dot(v,z));
 const eps=fp.map((v,i)=>mod(v-pi[i]*rp[i]));
 const ea=Apr.map((v,i)=>v-pi[i]*A[i]);
 const qp=mod(div(dot(w,fp)-2*Q*denp,den));
 eq(qp,div(dot(w,eps)-2*Q*dot(w,ea),den)+cov(f,pi));
 eq(E(f),2*Q);
 const coords=[1,2,4];
 const T=(b,g)=>g.map((v,i)=>{const j=i^b;return div(wt[i]*v+wt[j]*g[j],wt[i]+wt[j])});
 const P=g=>{const h=coords.map(b=>T(b,g));return g.map((_,i)=>div(sum(h.map(v=>v[i])),3))};
 for(const b of coords){
  const u=T(b,pi);
  const v=T(b,f);
  for(let i=0;i<n;i++){
   const j=i^b, a=wt[i]+wt[j];
   const e=div(w[i]*rp[i]*pi[i]+w[j]*rp[j]*pi[j],a);
   eq(T(b,f.map((v,l)=>mod(v*pi[l])))[i]-u[i]*v[i],e-u[i]*v[i]);
  }
 }
 const cp=cen(pi);
 let h=cp, trial=pi.map(()=>0);
 const K=k%6;
 for(let j=0;j<K;j++) {trial=trial.map((v,i)=>mod(v+h[i]));h=P(h)}
 const pt=P(trial);
 for(let i=0;i<n;i++)eq(h[i],cp[i]-trial[i]+pt[i]);
 let ph=h;for(let j=0;j<K;j++)ph=P(ph);
 eq(E(h.map(v=>mod(v*v))),cov(pi,ph));
 const dir=coords.map(b=>{
  const tu=T(b,trial), tf=T(b,f);
  return E(f.map((v,i)=>mod((v-tf[i])*(trial[i]-tu[i]))));
 });
 eq(cov(f,pi),div(sum(dir),3)+cov(f,h));
}
// An exact candidate zero of Q=mu1*mu2: r=(+/-1/2,1/2)
// equally at m=0. Pure field-dependent radial scores are (1,-1),
// hence Q'=1/4, despite zero intrinsic jet and zero d(log a)/dm.
const a=4, num1pr=2, mu2=div(2,a);
eq(div(num1pr,a)*mu2,inv(4));
assert.notEqual(inv(4),0);count++;
console.log(JSON.stringify({exactModularAssertions:count,prime:p,fixtures:128,candidateZeroReaderSlope:"1/4"}));
