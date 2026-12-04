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

let checks=0,cases=0;
for(const N of [4,6,8]){
 const g=sqrt(c(1,2));
 const cs=N===4?[c(1),c(0),c(-1),c(0)]:N===6?[c(1),c(1,2),c(-1,2),c(-1),c(-1,2),c(1,2)]:[c(1),g,c(0),neg(g),c(-1),neg(g),c(0),g];
 for(const m of [c(-1,N),c(0),c(1,N)]){
 let A=Array.from({length:N/2+1},()=>c(0)), B=A.slice();
 let K=[A.slice(),A.slice()];
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++){
  const [u,v,z]=[cs[i],cs[j],cs[k]];
  const W=sub(c(3),sum([u,v,z])), ss=sub(c(3),sum([sq(u),sq(v),sq(z)]));
  const w=add(add(c(1),m),W), C=div(add(add(sq(w),c(1)),ss),mul(c(2),w));
  const E=sub(sq(C),c(1)), S=E[1]===m0?c(0):sqrt(E);
  const R=pows(sub(C,S),N), dn=mul(mul(c(2),w),add(c(1),R[N]));
  const levels=[1,2].map(nu=>{const h=add(add(c(1),W),c(nu*nu,2*N*N)),d=sqrt(sub(sq(h),c(1)));return [d,pows(sub(h,d),N)];});
  for(let t=1;t<=N/2;t++){
   const a=E[1]===m0?c(0):div(mul(sub(w,C),sub(R[t],R[N-t])),mul(dn,S));
   const b=div(add(R[t],R[N-t]),dn), image=div(mul(c(2),R[N-t]),dn);
   assert.ok(sub(sub(b,image),a)[1]>=0n&&sub(add(b,a),image)[1]>=0n);
   assert.ok(b[0]>a[1]&&b[0]>-a[0]);checks+=2;
   if(i+j+k===0){assert.ok(image[0]>c(1,32)[1]);checks++;}
   A[t]=add(A[t],a);B[t]=add(B[t],b);
   if(t<N/2)levels.forEach(([d,rk],l)=>{K[l][t]=add(K[l][t],div(sub(rk[t],rk[N-t]),mul(mul(c(2),d),add(c(1),rk[N]))));});
  }
 }
 for(let t=1;t<=N/2;t++){
  const Cplus=add(B[t],A[t]),Cminus=sub(B[t],A[t]);
  const prod=mul(c(6),mul(Cplus,Cminus));
  const direct=mul(c(6),sub(sq(B[t]),sq(A[t])));
  assert.ok(prod[0]<=direct[1]&&direct[0]<=prod[1]);
  assert.ok(Cplus[0]>c(1,32)[1]&&Cminus[0]>c(1,32)[1]);
  assert.ok(prod[0]>c(6,1024)[1]);checks+=3;
  if(t<N/2)for(const row of K){
   // Earlier spatial sum is N^3 K_N; divide by N to obtain N^2 K_N.
   const scaled=div(row[t],c(N-2*t));
   assert.ok(scaled[0]>c(1,64)[1]&&scaled[1]<c(1000)[0]);checks++;
  }
  cases++;
 }
 }
}
console.log(JSON.stringify({checks,cases,scope:"spin-resolved native fixed-field AP contact finite intervals"}));
