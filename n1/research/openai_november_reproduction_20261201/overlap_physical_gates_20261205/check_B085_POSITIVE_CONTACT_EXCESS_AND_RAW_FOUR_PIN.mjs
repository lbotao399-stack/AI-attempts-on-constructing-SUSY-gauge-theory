import assert from "node:assert/strict";
const J = [[0n,1n],[-1n,0n]];
const mat = (n,m,f=()=>0n) => Array.from({length:n}, (_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
const mul=(a,b)=>mat(a.length,b[0].length,(i,j)=>a[i].reduce((s,x,k)=>s+x*b[k][j],0n));
const tr=a=>mat(a[0].length,a.length,(i,j)=>a[j][i]);
const plus=(a,b)=>mat(a.length,a[0].length,(i,j)=>a[i][j]+b[i][j]);
const pf=a=>{
 const n=a.length, memo=new Map([[0,1n]]);
 const rec=m=>{
  if(memo.has(m))return memo.get(m);
  const b=m&-m,i=31-Math.clz32(b), t=m^b;
  let out=0n,sgn=1n,s=t;
  while(s){const c=s&-s,j=31-Math.clz32(c);out+=sgn*a[i][j]*rec(t^c);s^=c;sgn=-sgn;}
  memo.set(m,out);return out;
 };
 return rec((1<<n)-1);
};
const det=a=>{
 const n=a.length,memo=new Map([[0,1n]]);
 const rec=m=>{
  if(memo.has(m))return memo.get(m);
  let out=0n, i=n;
  for(let b=m;b;b&=b-1)i--;
  let s=m,sgn=1n;
  while(s){let c=s&-s,j=31-Math.clz32(c);out+=sgn*a[i][j]*rec(m^c);s^=c;sgn=-sgn;}
  memo.set(m,out);return out;
 };
 return rec((1<<n)-1);
};
const charge=n=>mat(n,n,(i,j)=>(i>>1)===(j>>1)?J[i%2][j%2]:0n);
const diag=(d)=>mat(d.length,d.length,(i,j)=>i===j?d[i]:0n);
const border=(k,v)=>{const n=k.length,m=v[0].length;return mat(n+m,n+m,(i,j)=>i<n&&j<n?k[i][j]:i<n?v[i][j-n]:j<n?-v[j][i-n]:0n);};
let state=24448813, checks=0;
const rand=(n)=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return (state>>>8)%n;};
for(let r=0;r<750;r++){
 const n=2*(3+rand(3)), c=charge(n);
 const d=Array.from({length:n/2},()=>BigInt(rand(4))), A=diag(d.flatMap(x=>[x,x]));
 for(let i=0;i<n/2;i++)for(let j=i+1;j<n/2;j++){
   const a=BigInt(rand(7)-3), b=BigInt(rand(7)-3);
   const B=[[a,b],[b,-a]];
   for(let u=0;u<2;u++)for(let v=0;v<2;v++){
    A[2*i+u][2*j+v]=B[u][v];A[2*j+v][2*i+u]=-B[u][v];
   }
 }
 if(r%11===0)for(let i=0;i<n;i++)A[i][0]=A[0][i]=A[i][1]=A[1][i]=0n;
 const h=Array.from({length:n/2},()=>BigInt(rand(4))).flatMap(x=>[x,x]);
 const K=mul(c,A), L=mul(c,plus(A,diag(h.map(x=>x*x)))), p=pf(K), P=pf(L);
 assert(K.every((row,i)=>row.every((x,j)=>x===-K[j][i])));checks++;
 assert(p>=0n&&P>=p);checks++;
 for(const k of [1,2,3]){
  const W=mat(n,2*k,(i)=>h[i]===0n?0n:BigInt(rand(9)-4)),V=mul(diag(h),W),g=det(mul(tr(W),W));
  const b=pf(border(K,V));
  assert(g>=0n);checks++;
  const budget=k===1?P*P-p*p:(P-p)*(P-p);
  assert(b*b<=g*budget);checks++;
 }
}
const c=charge(4), K=mat(4,4), H=diag([1n,1n,1n,1n]), W=H;
assert.equal(pf(border(K,W))**2n, (pf(mul(c,H))-pf(K))**2n);checks++;
const R=[[0n,0n,1n,0n],[0n,0n,0n,-1n],[-1n,0n,0n,0n],[0n,1n,0n,0n]];
const KR=mul(c,R);
assert.equal(pf(KR),1n);checks++;
assert.equal(pf(border(KR,W))**2n, (pf(mul(c,plus(R,H)))-pf(KR))**2n);checks++;
console.log(checks+" exact integer assertions (algebraic fixtures, not native gauge sampling)");
