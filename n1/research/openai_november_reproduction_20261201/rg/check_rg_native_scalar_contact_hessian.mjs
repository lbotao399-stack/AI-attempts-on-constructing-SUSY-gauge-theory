// Exact algebra replay for the native mass Hessian contact.
import assert from "node:assert/strict";
const Tr=A=>A.reduce((s,r,i)=>s+r[i],0n);
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,a,k)=>s+a*B[k][j],0n)));
const diag=d=>d.map((a,i)=>d.map((_,j)=>i===j?a:0n));
const power=(A,n)=>n===1?A:mul(A,power(A,n-1));
const HS=A=>A.flat().reduce((s,a)=>s+a*a,0n);
const clamp=n=>n<0n?-n:n;
let z=29,q=0;
function sm(){z=(Math.imul(z,1664525)+1013904223)>>>0;return BigInt(z%11-5);}
for(let n=0;n<512;n++){
 const P=Array.from({length:4},()=>Array.from({length:4},sm));
 for(let i=0;i<4;i++){P[i][i]+=25n;for(let j=0;j<i;j++)P[i][j]=P[j][i];}
 const vt=Array.from({length:4},sm),wt=Array.from({length:4},sm),B=diag(vt),C=diag(wt);
 const k=sm(),l=sm(),d=(1n+k*k)*(1n+l*l),a=1n+l*l,b=1n+k*k;
 // S=(I+K)^-1 for a skew two-plane generator, represented as N/d.
 const N=[[a,-k*a,0n,0n],[k*a,a,0n,0n],[0n,0n,b,-l*b],[0n,0n,l*b,b]],R=mul(mul(P,N),P);
 const BV=mul(mul(P,B),P),BW=mul(mul(P,C),P);
 const t=Tr(mul(mul(mul(R,B),R),C));
 assert.equal(t,Tr(mul(mul(mul(N,BV),N),BW)));q++;
 assert(HS(mul(mul(N,BV),N))<=d**4n*HS(BV));q++;
 assert(t*t<=d**4n*HS(BV)*HS(BW));q++;
 const H1=power(P,2), H2=power(H1,2);
 for(const v of [vt,wt]){
   const cs=mul(mul(P,diag(v)),P);
   const rhs=v.reduce((s,a,i)=>s+a*a*H2[i][i],0n);
   let lhs=0n, lhsAbs=0n;
   for(let i=0;i<4;i++)for(let j=0;j<4;j++){
     lhs+=v[i]*v[j]*H1[i][j]**2n; lhsAbs+=clamp(v[i]*v[j])*H1[i][j]**2n;
   }
   assert.equal(lhs,HS(cs));q++;
   assert(lhsAbs<=rhs);q++;
 }
}
for(let a=0n;a<=24n;a++)for(let b=0n;b<=24n;b++){
 assert((a+b)**4n<=8n*(a**4n+b**4n));q++;
}
console.log(q+" exact native contact algebra and heat-weight fixtures");
