import assert from 'node:assert/strict';
let n=0;
for(let d=2n;d<22n;d++)for(let j=1n;j<d;j++)for(let k=0n;k<=d;k++){
 const t=k,s=j;
 // Q(t²)-t with common denominator 2*s*d*(d+s)².
 const L=(t*t+s*s)*(d+s)*(d+s)-(t*t-s*s)**2n-2n*s*t*(d+s)*(d+s);
 const R=(t-s)**2n*(d-t)*(d+t+2n*s);
 // Here Q numerator is obtained from its derivative at s² and its root at 1.
 assert.equal(L,R);assert.ok(R>=0n);n+=2;
}
for(let d=2n;d<22n;d++)for(let j=1n;j<d;j++)for(let k=0n;k<=d;k++){
 // Lower residual after multiplying by 2*d*j^3.
 assert.equal(2n*k*j**3n-3n*k*k*j*j+k**4n,k*(k-j)**2n*(k+2n*j));n++;
}
assert.ok(248n**2n*81n<5n*1000n**2n);
// (3/8-1/6)^2(1-1/6)>(1-3/8)^2(1/6-3/40)
assert.ok(25n*5n*64n*120n>25n*11n*576n*6n);n+=2;
console.log(n+" exact checks");
