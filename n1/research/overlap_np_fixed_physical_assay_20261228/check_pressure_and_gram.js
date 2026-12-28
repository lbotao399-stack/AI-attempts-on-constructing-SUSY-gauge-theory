#!/usr/bin/env node
"use strict";
// Deterministic exact rational checks for the algebraic criteria only.
// No lattice functional integral, pressure analyticity, gap, or VEV is tested.
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t;}return a}
function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero denominator");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),abs=a=>a[0]<0n?neg(a):a,eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],le=(a,b)=>a[0]*b[1]<=b[0]*a[1],P=(a,n)=>{let z=Q(1);for(let i=0;i<n;i++)z=mul(z,a);return z};
const sum=a=>a.reduce(add,Q(0)),prod=a=>a.reduce(mul,Q(1));let checks=0;
function check(x){if(!x)throw Error("fixture "+checks+" failed");checks++}
let state=20261228n;
function rand(n){state=(1103515245n*state+12345n)%2147483648n;return Number(state%BigInt(n))}
function signed(n){return rand(2*n+1)-n}
function rndQ(n=7){return Q(signed(n),1+rand(n))}
const Z=Q(0),I=Q(1);
// Exact finite-grid normalized profile analogue: each fine residue partition sums to 1/a0.
// Units a0=1 for this discrete fixture; d coarse cells, m fine sites per cell.
for(let d=2;d<=8;d++)for(let m=2;m<=7;m++){
 const values=Array(d*m).fill(null);
 for(let r=0;r<m;r++){const a=Array.from({length:d},()=>Q(1+rand(12)));const s=sum(a);for(let j=0;j<d;j++)values[j*m+r]=div(a[j],s)}
 for(let x=0;x<d*m;x++)check(eq(div(sum(Array.from({length:d},(_,j)=>values[(x+j*m)%(d*m)])),Q(d)),Q(1,d)));
}
// Terminal marked packing: exact finite-support disjoint sets with independently signed weights.
// Dual-number product versus explicit one-active-mark differentiation.  Profile 1 is homogeneous.
function dualMul(a,b){return [mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1]))]}
for(let trial=0;trial<150;trial++){
 const n=5,masks=Array.from({length:n},()=>1+rand(15)),a=Array.from({length:n},()=>rndQ()),b=Array.from({length:n},()=>rndQ()),c=rndQ();
 let direct=[Z,Z],explicit1=Z,explicit0=Z;
 for(let bits=0;bits<(1<<n);bits++){
   let used=0,inds=[],ok=true;for(let i=0;i<n;i++)if(bits>>i&1){if(used&masks[i]){ok=false;break}used|=masks[i];inds.push(i)}if(!ok)continue;
   const u=inds.reduce((z,i)=>dualMul(z,[a[i],b[i]]),[I,Z]);direct=[add(direct[0],u[0]),add(direct[1],u[1])];
   explicit0=add(explicit0,prod(inds.map(i=>a[i])));
   explicit1=add(explicit1,sum(inds.map(i=>mul(b[i],prod(inds.filter(j=>j!==i).map(j=>a[j]))))));
 }
 direct=dualMul([I,c],direct);explicit1=add(explicit1,mul(c,explicit0));
 check(eq(direct[0],explicit0)&&eq(direct[1],explicit1));
 if(!eq(explicit0,Z)){
   const a0=Q(1,2+rand(5)),d=mul(a0,Q(2+rand(5))),V=P(div(d,a0),4);
   const pprime=div(div(explicit1,explicit0),V);
   check(eq(div(pprime,P(a0,4)),div(div(explicit1,explicit0),P(d,4))));
 }
}
// Cauchy central difference: finite polynomial coefficient majorants and geometric odd tail.
for(let trial=0;trial<500;trial++){
 const R=Q(1+rand(8),1+rand(8)),B=Q(1+rand(8),1+rand(8)),h=mul(R,Q(1+rand(8),10)),n=3+rand(16);
 const a=Array.from({length:n+1},(_,j)=>mul(div(B,P(R,j)),Q(signed(10),10)));
 const evalAt=x=>sum(a.map((v,j)=>mul(v,P(x,j))));
 const err=abs(sub(a[1],div(sub(evalAt(h),evalAt(neg(h))),mul(Q(2),h))));
 const bound=div(mul(B,P(h,2)),mul(P(R,3),sub(I,P(div(h,R),2))));
 check(le(err,bound));
 // Geometric tail exact majorization for arbitrary finite odd truncation.
 const odd=sum(Array.from({length:8},(_,i)=>div(mul(B,P(h,2+2*i)),P(R,3+2*i))));
 check(le(odd,bound));
}
// Guaranteed small radius from exponential-size (or any M>=1) absolute analytic majorant.
for(let M=1;M<=100;M++){const r=Q(1,4*M);check(le(div(mul(Q(M),r),sub(I,r)),Q(1,3)));check(le(mul(Q(2*M),r),Q(1,2)))}
// Reflected positive spectral Gram: rank-one zero eigenspace, transfer eigenvalues in [0,r].
for(let trial=0;trial<500;trial++){
 const r=Q(1+rand(8),10),w0=abs(rndQ()),w=Array.from({length:5},()=>abs(rndQ())),lambda=w.map(()=>mul(r,Q(rand(11),10)));
 const C0=add(w0,sum(w)),CT=add(w0,sum(w.map((x,i)=>mul(x,lambda[i]))));
 const lower=div(sub(CT,mul(r,C0)),sub(I,r));
 check(le(lower,w0)&&le(w0,CT)&&le(CT,C0));
}
// Algebraic mixed P0 caution: a second zero-energy component is not the rank-one vacuum mean.
const r=Q(1,2),C0=I,CT=I,chosenMeanSquared=Z;
check(!le(div(sub(CT,mul(r,C0)),sub(I,r)),chosenMeanSquared));
console.log("PASS",checks,"exact rational checks; algebra only, no physical VEV or grade.");
