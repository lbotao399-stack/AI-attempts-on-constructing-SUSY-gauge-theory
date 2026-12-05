// Finite Fourier alias replay; no claim about interacting gauge measures.
import assert from 'node:assert/strict';
const PI=Math.PI, hull=[3,9,27,81];
const lam=(a,b,c)=>4*(Math.sin(a/2)**2+Math.sin(b/2)**2+Math.sin(c/2)**2);
let assertions=0,largestResidual=0,ratios=[];
for(const L of hull){
 let sMax=0;
 for(let j=0;j<L;j++){
  let a=0,b=0;
  for(let t=0;t<L;t++){a+=Math.cos(2*PI*j*t/L);b+=Math.sin(2*PI*j*t/L);}
  sMax=Math.max(sMax,Math.abs(a*a+b*b-(j===0?L*L:0)));
  assert(sMax<1e-17);assertions++;
 }
 const H=(L-1)/2;
 function aliases(v,omitZero){
  let s=0;
  for(let a=-H;a<=H;a++)for(let b=-H;b<=H;b++)for(let c=-H;c<=H;c++){
   if(omitZero && a===0&&b===0&&c===0)continue;
   s+=1/(L*L*lam((v[0]+2*PI*a)/L,(v[1]+2*PI*b)/L,(v[2]+2*PI*c)/L));
  }
  return s;
 }
 const K=aliases([0,0,0],true);
 ratios.push([L,K/L]);
 assert(K/L>0.1 && K/L<0.4);assertions++;
 for(const q of [0.125,0.25,0.5,0.9])for(const u of [[1,0,0],[2/3,2/3,1/3],[0.8,-0.6,0]]){
  let v=u.map(x=>x*q), C=aliases(v,false), Ct=aliases(v,true);
  assert(Math.abs(C-Ct-1/(L**2*lam(...v.map(x=>x/L))))<1e-8);assertions++;
  assert(Math.abs(Ct-aliases(v.map(x=>-x),true))<1e-8);assertions++;
  let val=Math.abs(C-q**(-2)-K)/(q*q+L**(-2));
  largestResidual=Math.max(largestResidual,val);assert(val<0.1);assertions++;
 }
}
console.log(JSON.stringify({assertions, largestResidual,ratios}));
