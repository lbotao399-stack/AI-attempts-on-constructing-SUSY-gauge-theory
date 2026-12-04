import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d);
const sub=(x,[c,d])=>add(x,[-c,d]);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const div=([a,b],[c,d])=>q(a*d,b*c);
const pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n));
const le=([a,b],[c,d])=>a*d<=b*c;
let tests=0;
const ok=x=>{assert(x);tests++};
const eq=(x,y)=>{assert.deepStrictEqual(x,y);tests++};
for(let n=3;n<=21;n++)for(let i=1;i<n;i++){
 const r=q(i,n),R=pow(r,2);
 const f=div(mul(q(2),r),add(q(1),R));
 const u=div(mul(q(2),sub(q(1),R)),add(q(1),R)); // a lambda
 for(let N=2;N<=14;N++){
  const all=mul(f,sub(q(1),pow(R,N)));
  for(let j=1;j<N;j++){
   let shell=q(0),tail=q(0);
   for(let k=0;k<N;k++){
    const z=mul(u,pow(r,2*k+1));
    if(k<j)shell=add(shell,z); else tail=add(tail,z);
   }
   eq(add(shell,tail),all);
   ok(le(tail,mul(f,pow(R,j))));
   // Positive forward + thermal wrap Gram; one reflected bulk time b=N+1.
   const M=8*N,b=N+1;
   let wrap=q(0);
   for(let k=0;k<N;k++)wrap=add(wrap,mul(u,pow(r,M-2*k-1)));
   const X=pow(R,b),Y=pow(r,M-2*b);
   const U=add(pow(all,2),pow(wrap,2)), V=add(pow(X,2),pow(Y,2));
   const W=add(mul(all,X),mul(wrap,Y));
   eq(sub(mul(U,V),pow(W,2)),pow(sub(mul(all,Y),mul(wrap,X)),2));
  }
 }
}
console.log(tests+' exact rational checks');
