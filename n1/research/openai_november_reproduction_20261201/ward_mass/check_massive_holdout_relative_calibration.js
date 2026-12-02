"use strict";
const assert = require("node:assert/strict");
const det = (a,b,c,d) => a*d-b*c;
let checks=0;
for(let k=0n;k<3200n;k++){
 const f=j=>(k*(13n+7n*j)+19n*j*j+3n*j*k*k)%97n-48n;
 const [c1,t1,c2,t2,r1,r2,c3,t3,r3]=Array.from({length:9},(_,j)=>f(BigInt(j+1)));
 const d=det(c1,t1,c2,t2);
 if(d===0n)continue;
 const u=det(r1,t1,r2,t2), v=det(c1,r1,c2,r2);
 const h=d*r3-c3*u-t3*v;
 assert(h===c1*(t2*r3-r2*t3)-t1*(c2*r3-r2*c3)+r1*(c2*t3-t2*c3)); checks++;
 const alpha=17n,beta=-11n;
 const s1=r1+alpha*c1+beta*t1, s2=r2+alpha*c2+beta*t2, s3=r3+alpha*c3+beta*t3;
 const uu=det(s1,t1,s2,t2), vv=det(c1,s1,c2,s2);
 assert(uu===u+alpha*d && vv===v+beta*d); checks++;
 assert(d*s3-c3*uu-t3*vv===h); checks++;
}
console.log(checks+" exact determinant and calibration invariance checks");
