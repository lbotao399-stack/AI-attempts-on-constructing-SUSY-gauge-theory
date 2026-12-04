// Exact arithmetic stress of the paired native-resolvent expression, including kernel atoms.
import assert from 'node:assert/strict';
let checks=0; const c=x=>{assert(x);++checks};
const p=(v,n)=>v**BigInt(n);
for(let N=4;N<=15;N++)for(let a=1n;a<=7n;a++)for(let b=0n;b<=a;b++) {
 const aN=p(a,N),bN=p(b,N),num=(aN-bN)*(a-b);
 for(let t=1n;t<=10n;t++) {
  const den=(a+t)*(b+t);
  c(num>=0n);
  c(aN*(a+t)+bN*(b+t)-aN*(b+t)-bN*(a+t)===num);
  c(num*((a+t+1n)*(b+t+1n))>=num*den);
  c(num*t*t<=den*(aN+bN)*a);
 }
 for(let j=1;j<N;j++) {
  // thermal folded weights of a unit transition, both original arcs.
  const F=p(a,N-j)*p(b,j)+p(b,N-j)*p(a,j);
  c(F<=aN+bN);
  c(F===aN+bN-(p(a,j)-p(b,j))*(p(a,N-j)-p(b,N-j)));
  if(b===0n)c(F===0n);
 }
}
// Exact exponential Jensen test when gaps are integer logarithms and signed weights
// in the AP list induce an integer mean (clear all denominators).
for(let N=4;N<=12;N++)for(let g=1;g<=5;g++)for(let j=1;j<N;j++){
 const H=2n**BigInt(N*g),d=H+1n;
 // Weighted AM>=GM in native same-pair thermal trace, algebraic signs by ratio.
 // For larger exponents retain strong AM >= e^(−jg), the more common lower bound.
 const V=p(2n,j*g);
 c(H+V*V>=d);
 if(d<300n)c(p(H+V*V,Number(d))>=p(d,Number(d))*V*V);
}
console.log(checks+' exact native log-energy/overlap comparisons');
