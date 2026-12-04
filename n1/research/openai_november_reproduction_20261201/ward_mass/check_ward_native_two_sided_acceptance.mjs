import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{a=BigInt(a); b=BigInt(b); if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const neg=([a,b])=>[-a,b];
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const le=([a,b],[c,d])=>a*d<=c*b;
const eq=(a,b)=>assert.deepEqual(a,b);
const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||Q(0),b[i]||Q(0)));
const sc=(a,b)=>a.map(x=>mul(x,b));
const T=[[Q(1)],[Q(0),Q(1)]];
for(let n=2;n<=128;n++)T.push(plus([Q(0),...sc(T[n-1],Q(2))],sc(T[n-2],Q(-1))));
const evalp=(a,x)=>a.reduceRight((z,c)=>add(mul(z,x),c),Q(0));
const fac=n=>{let z=1n;for(let j=2n;j<=BigInt(n);j++)z*=j;return z};
const choose=(n,k)=>fac(n)/(fac(k)*fac(n-k));
const even=n=>fac(2*n)/(2n**BigInt(n)*fac(n));
const mom=n=>{if(n%2)return Q(0);let z=Q(0);for(let j=0;j<=n;j++)z=add(z,mul(Q((j%2?-1n:1n)*choose(n,j)),Q(even(j)*even(n-j),2n**BigInt(n)*fac(n+1))));return z};
const moms=Array.from({length:129},(_,i)=>mom(i));
const mean=a=>a.reduce((z,c,i)=>add(z,mul(c,moms[i])),Q(0));
let checks=0;
for(let n=0;n<=128;n++){
eq(evalp(T[n],Q(1)),Q(1));eq(evalp(T[n],Q(-1)),Q(n%2?-1:1));checks+=2;
for(let j=0;j<16;j++){assert(le(Q(-1),evalp(T[n],Q(j-8,8)))&&le(evalp(T[n],Q(j-8,8)),Q(1)));checks++}
}
eq(moms[2],Q(1,6));eq(moms[4],Q(3,40));checks+=2;
let tc=Q(0), cc=Q(2), old=Q(2);
for(let m=1;m<=64;m++){
tc=add(tc,Q(2,4*m*m-1));
eq(add(tc,Q(1,2*m+1)),Q(1));
const step=mul(Q(m%2?4:-4,4*m*m-1),mean(T[2*m]));
cc=add(cc,step);
const err=Q(2,2*m+1);
// The true absolute moment times pi is 1.
assert(le(add(cc,neg(err)),Q(1))&&le(Q(1),add(cc,err)));
assert(le(err,old));old=err;checks+=3;
}
console.log({checks, degree:128, scaledBenchmark:1});
