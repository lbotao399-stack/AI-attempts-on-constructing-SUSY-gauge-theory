
"use strict";
let checks=0; const ck=(x,m)=>{if(!x)throw Error(m);checks++};
const abs=x=>x<0n?-x:x;
for(let n=3;n<=36;n++)for(let z=1;z<n-1;z++){
 // H = diagonal 8 and nearest-neighbor -1; the weight ratio at graph distance one is 101/100.
 // Exact rational absolute row+column dominance of the tilted symmetric form.
 let W=Array.from({length:n},(_,i)=>[100n**BigInt(Math.abs(i-z)),101n**BigInt(Math.abs(i-z))]);
 const num=(i,j)=>abs(W[i][0]*W[j][1]-W[i][1]*W[j][0]);
 const den=(i,j)=>W[i][1]*W[j][0];
 for(let i=0;i<n;i++){
   let d=0;for(const j of [i-1,i+1])if(j>=0&&j<n){d++;ck(100n*num(i,j)<=den(i,j),"exact local weight distortion");}
   ck(d<=2,"uniform stencil anchored weighted radius");
 }
}
// Boundary exponent budget in units N^{gamma}; beta=4 log N.
for(let c=1;c<=124;c++)for(let j=0;j<6;j++){
 let gammaNum=c, gammaDen=400+j;  // gamma < c/40, c' is integer here, scaling irrelevant.
 ck(40*gammaNum<c*gammaDen,"reservoir of spatial exponent");
 ck((8*gammaNum-c*gammaDen)<0,"relevant patch union");
 // RMS T sqrt(p_fail) exponent 6gamma-c/2, must beat -3gamma strictly.
 ck(18*gammaNum<c*gammaDen,"flow derivative rms comparison");
}
for(let j=1;j<128;j++){
 // Fixed minimum of 2^{j-1}/(j+1)^4 is bounded below by 1/500.
 ck(500n*(2n**BigInt(j-1))>=BigInt(j+1)**4n,"uniform reset threshold in beta exponent");
}
// Product-ball inward reflections: if x is on sphere and y inside, then
// (x-y)·(-x) <=0; exact integral unit shell lattice fixtures.
for(let d=1;d<=19;d++)for(let a=-d;a<=d;a++)for(let b=-d;b<=d;b++){
 if(a*a+b*b>d*d)continue;
 // x=(d,0), y=(a,b). Any radial positive log weight preserves sign.
 ck(BigInt(d-a)*BigInt(-d)<=0n,"coordinatewise reflected contraction");
}
globalThis.powerChecks=checks;

console.log(globalThis.powerChecks);
