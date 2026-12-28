// E14 exact nonplateau central bilinear identity; node check_nonplateau_mass.js
// Scale both sides by 16; all arithmetic is exact integers.
"use strict";
const range=(lo,hi)=>Array.from({length:hi-lo+1},(_,i)=>BigInt(lo+i));
let n=0;
for (const fm of range(-3,3)) for (const f of range(-2,2))
for (const fp of range(-3,3)) for (const xm of range(-3,3))
for (const x of range(-2,2)) for (const xp of range(-3,3)) {
 const nf=fp-fm, df=fp+fm-2n*f, nx=xp-xm, dx=xp+xm-2n*x;
 const mp=xp*xp, mm=xm*xm, m=x*x, nm=mp-mm, dm=mp+mm-2n*m;
 const lhs=8n*((fp+f)*xp*x-(fm+f)*xm*x);
 const rhs=8n*(fp*mp-fm*mm)-2n*(nf*dm+df*nm)
             -8n*f*nx*dx-2n*df*nx*dx-nf*nx*nx-nf*dx*dx;
 if(lhs!==rhs) throw Error("fixture "+n);
 ++n;
}
if(n!==60025) throw Error("fixture count");
console.log("PASS",n);
// The algebra holds for any symmetric bilinear B by polarization; this
// finite scalar replay is not the proof or a normalized lattice estimate.