"use strict";
const assert=require("node:assert/strict");
const c=1,lambda=1.2;
function flat(N,k){
 const per=N**(-2*k),f=per*c**(2*k),g=f*lambda**(2*k);
 const spatial=Array.from({length:N},(_,j)=>1-Math.cos(2*Math.PI*(j-N/2)/N));
 const time=Array.from({length:N},(_,j)=>1-Math.cos(2*Math.PI*(j-N/2+0.5)/N));
 let press=0,count=0;
 for(const a of spatial)for(const b of spatial)for(const d of spatial)for(const e of time){
   const w=a+b+d+e, rho=Math.sqrt(1+2*(a*b+a*d+a*e+b*d+b*e+d*e));
   const h=.5*(1+(w-1)/rho);
   const hp=h**k;
   count+=6*(f/(hp+f)-f/(1+f));
   press+=6/(2*k)*(Math.log((hp+g)/(hp+f))-Math.log((1+g)/(1+f)));
 }
 return {count,press};
}
const Q=12*c**4/Math.PI**2,B=3*c**4*(lambda**4-1)/Math.PI**2;
for(const N of [12,20,28,36,48]){
 const two=flat(N,2),three=flat(N,3);
 assert(Number.isFinite(two.count)&&Number.isFinite(two.press)&&three.count>0);
 console.log(JSON.stringify({N,k2Count:two.count,k2CountMinusLog:two.count-Q*Math.log(N),k2Octave:two.press,k2OctaveMinusLog:two.press-B*Math.log(N),k3Count:three.count,k3Octave:three.press}));
}
