import assert from 'node:assert/strict';
const U=10n**45n, m0=0n;
function f(a,b){if(b<0n)return f(-a,-b);let q=a/b;if(a%b<0n)q--;return q;}
const c=(a,b=1)=>[f(BigInt(a)*U,BigInt(b)),-f(-BigInt(a)*U,BigInt(b))];
const add=([a,b],[d,e])=>[a+d,b+e],neg=([a,b])=>[-b,-a],sub=(a,b)=>add(a,neg(b));
function mul(a,b){const T=a.flatMap(x=>b.map(y=>x*y)).sort((x,y)=>x<y?-1:x>y?1:0);return[f(T[0],U),-f(-T[3],U)];}
function div(a,b){assert.ok(b[0]>0n);const T=a.flatMap(x=>b.map(y=>[f(x*U,y),-f(-x*U,y)]));return[T.reduce((v,x)=>v<x[0]?v:x[0],T[0][0]),T.reduce((v,x)=>v>x[1]?v:x[1],T[0][1])];}
function isqrt(n){assert.ok(n>=0n);if(n<=1n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b}}
const sqrt=([a,b])=>[isqrt(a*U),isqrt(b*U)+1n];
const sq=a=>mul(a,a), sum=a=>a.reduce(add,c(0)), pows=(a,n)=>{const z=[c(1)];for(let i=1;i<=n;i++)z.push(mul(z.at(-1),a));return z;};
let checks=0, actualCases=0;
for(const N of [4,6]){
 const cs=N===4?[c(1),c(0),c(-1),c(0)]:[c(1),c(1,2),c(-1,2),c(-1),c(-1,2),c(1,2)];
 for(const m of [c(-1,2),c(1,2),c(-1,N),c(0),c(1,N)]){
 let A=Array.from({length:N/2+1},()=>c(0)), B=A.slice(), K=A.slice();
 for(const u of cs)for(const v of cs)for(const z of cs){
  const W=sub(c(3),sum([u,v,z])), ss=sub(c(3),sum([sq(u),sq(v),sq(z)]));
  const w=add(add(c(1),m),W), C=div(add(add(sq(w),c(1)),ss),mul(c(2),w));
  const E=sub(sq(C),c(1));
  const S=E[1]===m0?c(0):sqrt(E);
  const R=pows(sub(C,S),N);
  const dn=mul(mul(c(2),w),add(c(1),R[N]));
  const k=add(add(c(1),W),c(1,2*N*N)), d=sqrt(sub(sq(k),c(1))), rk=pows(sub(k,d),N);
  for(let t=1;t<=N/2;t++){
   const a=E[1]===m0?c(0):div(mul(sub(w,C),sub(R[t],R[N-t])),mul(dn,S));
   const b=div(add(R[t],R[N-t]),dn);
   assert.ok(b[0]>a[1]&&b[0]>-a[0]);checks++;
   A[t]=add(A[t],a);B[t]=add(B[t],b);
   if(t<N/2)K[t]=add(K[t],div(sub(rk[t],rk[N-t]),mul(mul(c(2),d),add(c(1),rk[N]))));
  }
 }
 for(let t=1;t<=N/2;t++){
  assert.ok(sub(sq(A[t]),sq(B[t]))[1]<m0);
  if(t<N/2)assert.ok(K[t][0]>m0);
  checks+=(t<N/2?2:1);actualCases++;
 }
 }
}
console.log(JSON.stringify({checks,actualCases,scope:"exact outward actual AP-Wilson flat Fourier contractions"}));
