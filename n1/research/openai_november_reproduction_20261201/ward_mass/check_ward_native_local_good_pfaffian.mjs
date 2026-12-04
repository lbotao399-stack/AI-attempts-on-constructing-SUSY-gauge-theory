// Exact skew path, modular Chebyshev propagation and polynomial integration checks.
import assert from 'node:assert/strict';
let checks=0;
const ck=x=>{assert(x);checks++};
const p=1000003,m=x=>((x%p)+p)%p;
const inv=a=>{if(!m(a))throw Error('singular modular denominator');let s=1,b=m(a),n=p-2;while(n){if(n&1)s=m(s*b);b=m(b*b);n>>=1;}return s};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const Z=n=>I(n).map(r=>r.map(()=>0));
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const sc=(A,s)=>A.map(r=>r.map(x=>m(x*s)));
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>m(x+B[i][j])));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((t,x,k)=>m(t+x*B[k][j]),0)));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const pe=(P,t)=>P.reduceRight((u,x)=>m(x+u*t),0);
const padd=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>m((a[i]||0)+(b[i]||0)));
const pm=(a,b)=>a.reduce((u,x,i)=>padd(u,Array(i).fill(0).concat(b.map(y=>m(x*y)))),[0]);
const pcoef=(a,k)=>a.map(x=>m(x*k));
function cheb(k){
 const a2=inv(16),b2=169,d=inv(b2-a2),x=[m((b2+a2)*d),m(-2*d)];
 let u=[1],v=x;
 for(let j=1;j<k;j++)[u,v]=[v,padd(pcoef(pm(x,v),2),pcoef(u,-1))];
 const r=pcoef(v,inv(v[0]));
 return {r,q:padd([1],pcoef(r,-1)).slice(1)};
}
const MP=(P,A)=>P.reduceRight((Y,x)=>add(mul(Y,A),sc(I(A.length),x)),Z(A.length));
function skewLine(n,s){
 const D=sc(I(n),5);
 for(let i=0;i<n;i++){
  const j=(i+1)%n,t=m((i+1===n?-1:(i%2?1:-1))*s);
  D[i][j]=D[j][i]=t;
 }
 return D.flatMap((r,i)=>[
  r.flatMap(x=>[0,x]),r.flatMap(x=>[m(-x),0])]);
}
for(let n=8;n<=13;n++)for(let s=1;s<=6;s++)for(let k=1;k<=3;k++){
 const A=skewLine(n,s),At=tr(A),H=mul(At,A),{r,q}=cheb(k),L=mul(MP(q,H),At);
 ck(eq(add(mul(L,A),MP(r,H)),I(2*n)));
 const rad=2*k-1;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  const d=Math.min(Math.abs(i-j),n-Math.abs(i-j));
  if(d>rad)for(let b=0;b<2;b++)for(let c=0;c<2;c++)ck(L[2*i+b][2*j+c]===0);
 }
 const indexes=Array.from({length:n},(_,i)=>i).filter(i=>Math.min(i,n-i)<=rad).flatMap(i=>[2*i,2*i+1]);
 const C=indexes.map(i=>indexes.map(j=>A[i][j]));
 const LC=mul(MP(q,mul(tr(C),C)),tr(C));
 for(let i=0;i<2;i++)for(let j=0;j<2;j++)ck(LC[i][j]===L[i][j]);
}
for(let n=2;n<=16;n++){
 const weights=Array.from({length:n},(_,i)=>{
  let poly=[1];for(let j=0;j<n;j++)if(j!==i)poly=pm(poly,pcoef([m(-j),1],inv(i-j)));
  return m(poly.reduce((a,b,k)=>a+b*inv(k+1),0));
 });
 for(let k=0;k<n;k++)ck(m(weights.reduce((u,w,i)=>u+w*pe(Array(k).fill(0).concat([1]),i),0))===inv(k+1));
}
for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)for(let s=0;s<=12;s++)for(const U of [-1,1]){
 const diag=12*(x*x+y*y), full=12*(x-U*y)**2;
 ck(diag-2*s*U*x*y>=0 && diag-2*s*U*x*y===((12-s)*diag+s*full)/12);
}
console.log(checks+" exact skew path, AP-seam support, inverse residual, and polynomial integral checks");