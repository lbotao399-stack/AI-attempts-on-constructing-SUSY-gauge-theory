"use strict";
const assert = require("node:assert/strict");
function pf(A){return A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2];}
let ncheck=0;
for(let u=0n;u<=9n;u++) for(let v=0n;v<=9n;v++){
  // C=diag(J,-J); Z^{1/2}=diag(u I_2,v I_2)
  const t=u*v,A=[[0n,1n,0n,t],[-1n,0n,-t,0n],[0n,t,0n,-1n],[-t,0n,1n,0n]];
  assert.equal(-pf(A),1n+u*u*v*v);ncheck++;
}
function binomial(n,k){let a=1n;for(let j=1;j<=k;j++)a=a*BigInt(n-j+1)/BigInt(j);return a;}
for(let n=1;n<=32;n++){
  // At alpha=1/2, p=1/5. Bare/final scalar weights identical.
  // Use denominator 2*5^n for the mixture.
  let z=0n,s=0n,s2=0n;
  for(let k=0;k<=n;k++){const w=binomial(n,k)*4n**BigInt(n-k)+(k===0?5n**BigInt(n):0n);z+=w;s+=BigInt(k)*w;s2+=BigInt(k*k)*w;}
  const N=BigInt(n);
  assert.equal(10n*s,N*z);
  assert.equal(100n*(s2*z-s*s),(8n*N+N*N)*z*z);
  ncheck++;
}
console.log(ncheck+" exact checks passed");
