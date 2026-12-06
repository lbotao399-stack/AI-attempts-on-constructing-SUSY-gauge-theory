"use strict";
const assert = require("node:assert/strict");
let c=0;
// h=a/b, x=u/v and mu²=t/w. Check transformed mass and its vacuum factor.
for(let b=1n;b<=9n;b++)for(let a=0n;a<=b;a++)
for(let v=1n;v<=8n;v++)for(let u=0n;u<=v;u++)
for(let w=1n;w<=7n;w++)for(let t=0n;t<=w;t++){
  const hx=a*v+u*(b-a);
  const A=hx*w+t*b*v;
  const B=a*v*(w+t)+(u*w+t*v)*(b-a);
  assert.equal(A,B);c++;
}
// Complex-mass conjugate factor, k=2, using x=u/v and mu²=t/w.
for(let b=1n;b<=9n;b++)for(let a=0n;a<=b;a++)
for(let v=1n;v<=8n;v++)for(let u=0n;u<=v;u++)
for(let w=1n;w<=7n;w++)for(let t=0n;t<=w;t++){
  const hx=a*v+u*(b-a);
  const re=a*v*w+u*w*(b-a),im=a*v*t+t*v*(b-a);
  assert.equal((hx*w)**2n+(t*b*v)**2n,re**2n+im**2n);c++;
}
console.log(c+" exact checks passed");
