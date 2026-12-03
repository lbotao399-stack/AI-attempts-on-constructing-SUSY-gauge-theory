#!/usr/bin/env node
// Midpoint diagnostic for the proven large-clock expansion; not an interval proof.
function replay(N){
 const t=N/3, values=Array.from({length:N/2+1},(_,i)=>{
   const p=2*Math.PI*i/N;return [Math.cos(p),Math.sin(p)**2,(i===0||i===N/2)?1:2];
 });
 let minus=0,plus=0,delta=0;
 for(const [c,x,r] of values)for(const [d,y,s] of values)for(const [e,z,v] of values){
   const B=3.5-c-d-e,S=x+y+z,D=Math.sqrt(((B-1)**2+S)*((B+1)**2+S));
   const q=2*B/(B*B+1+S+D);
   const g=k=>(q**k-q**(N-k))/((1+q**N)*D);
   const f=B*g(t)-(g(t-1)+g(t+1))/2, k=(g(t-1)-g(t+1))/2;
   minus+=r*s*v*(f-k);plus+=r*s*v*(f+k);delta+=r*s*v*c*(f-k);
 }
 const predicted=-2*2**(-t)*(3/(4*Math.PI*t))**1.5;
 return {N,leading:minus/(N**3*predicted),wrongSpin:plus/(N**3*predicted),spatialChange:(delta-minus)/(N**3*predicted)};
}
for(const N of [36,48,72,96,144,192])console.log(JSON.stringify(replay(N)));
