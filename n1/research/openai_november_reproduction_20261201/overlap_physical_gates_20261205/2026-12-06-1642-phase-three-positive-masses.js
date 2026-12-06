"use strict";
const assert=require("node:assert/strict");
let n=0;
for(let a=0n;a<=80n;a++)for(let b=1n;b<=80n;b++){
  // q=a/b. r'(q)=(1+6q)/[(1+q)(1+2q)(1+3q)].
  const P=(b+a)*(b+2n*a)*(b+3n*a);
  assert.equal(P-(b*b+a*a)*(b+6n*a),10n*a*a*b); n++;
  assert.equal(P-6n*a*(b*b+a*a),b*b*b+11n*a*a*b); n++;
  assert(P*(b*b+a*a)>=b**5n); n++;
}
console.log(n+" exact comparisons passed");
