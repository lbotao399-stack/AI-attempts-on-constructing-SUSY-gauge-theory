"use strict";
const assert=require("node:assert/strict");
let checks=0;
for(let b=1n;b<=20n;b++)for(let a=0n;a<=b;a++)
for(let v=2n;v<=15n;v++)for(let u=1n;u<v;u++){
 // h=a/b, eta=u/v; E=eta²/(h+eta²), A=eta²/q.
 const En=u*u*b, Ed=a*v*v+En, Ad=En+(v*v-u*u)*a;
 assert(En*Ad<=En*Ed);
 // E² <= A² <= (1+eta²)A−eta². Avoid division.
 assert(En*En*Ad*Ad<=En*En*Ed*Ed);
 assert(En*En*v*v<=((v*v+u*u)*En-u*u*Ad)*Ad);
 // A = eta² + eta(1+eta) Re (D_eta^{-1}−I)
 assert.equal(En*v*v,u*u*Ad+u*u*(v*v-u*u)*(b-a));
 checks+=4;
}
console.log(checks+" exact comparisons");