// Exact rational thermal-gap kernel inequalities including zero transfer.
import assert from "node:assert/strict";
let n=0;
for(let N=3;N<=32;N++)for(let t=1;2*t<=N;t++)
for(let a=1n;a<=9n;a++)for(let b=0n;b<=a;b++){
  const den=a**BigInt(N)+b**BigInt(N);
  const num=a**BigInt(N-t)*b**BigInt(t)+b**BigInt(N-t)*a**BigInt(t);
  const ca=a**BigInt(t), cb=b**BigInt(t);
  assert(num*ca>=den*cb);
  assert(num*ca<=2n*den*cb);
  assert(den-num===(a**BigInt(t)-b**BigInt(t))*(a**BigInt(N-t)-b**BigInt(N-t)));
  assert(num<=den);
  if(b===0n)assert(num===0n);
  n+=4+(b===0n?1:0);
}
console.log(n+" exact thermal-gap inequalities");
