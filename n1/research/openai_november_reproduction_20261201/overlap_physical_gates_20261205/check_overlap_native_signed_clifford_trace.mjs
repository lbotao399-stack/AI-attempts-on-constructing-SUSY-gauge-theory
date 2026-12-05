// Exact linear-kinetic trace replay on paired normal GW blocks, H not commuting.
let ncheck=0;const ck=z=>{if(!z)throw Error("check "+ncheck);ncheck++;};
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const frac=(a,b=1n)=>{const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g];};
const plus=(s,t)=>frac(s[0]*t[1]+s[1]*t[0],s[1]*t[1]);
const neg=(s)=>[-s[0],s[1]];
const prod=(s,t)=>frac(s[0]*t[0],s[1]*t[1]);
const eq=(s,t)=>s[0]*t[1]===s[1]*t[0];
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((v,x,k)=>plus(v,prod(x,B[k][j])),frac(0n))));
const sum=(A,B,k=frac(1n))=>A.map((r,i)=>r.map((x,j)=>plus(x,prod(k,B[i][j]))));
const trace=A=>A.reduce((v,r,i)=>plus(v,r[i]),frac(0n));
let q=17n;const rng=()=>{q=(48271n*q)%2147483647n;return q%23n-11n;};
const I=mat(4,(i,j)=>frac(i===j?1n:0n)), O=frac(0n), half=frac(1n,2n);
const angles=[[1n,0n,1n],[3n,4n,5n],[-3n,4n,5n],[7n,24n,25n],[-7n,-24n,25n],[-15n,8n,17n]];
for(let k=0;k<192;k++){
  const [a,b,d]=angles[k%angles.length], [x,y,z]=angles[Math.floor(k/3)%angles.length];
  const V=mat(4,(i,j)=>i===j?frac(i<2?a:x,i<2?d:z):j===i+1&&i%2===0?frac(i<2?b:y,i<2?d:z):i===j+1&&j%2===0?frac(i<2?-b:-y,i<2?d:z):O);
  const S=mat(4,(i,j)=>j===i+1&&i%2===0?frac(i<2?-b:-y,i<2?d+a:z+x):i===j+1&&j%2===0?frac(i<2?b:y,i<2?d+a:z+x):O);
  const D=sum(mat(4,(i,j)=>prod(I[i][j],half)),V,half);
  const A=mul(tr(D),D); const F=mat(4,(i,j)=>i===j?frac(i<2?2n:7n):O);
  const R=mat(4,()=>frac(rng()));const H=sum(mul(tr(R),R),I);
  const VH=mul(V,H);const CW=sum(mat(4,(i,j)=>prod(VH[i][j],half)),tr(VH),neg(half));
  const one=trace(mul(mul(CW,F),S));const two=trace(mul(H,mul(sum(I,A,frac(-1n)),F)));
  ck(eq(one,prod(frac(2n),two)));ck(one[0]>=0n);
  const rD=mul(D,sum(I,S)); I.forEach((rr,i)=>rr.forEach((v,j)=>ck(eq(v,rD[i][j]))));
}
console.log(JSON.stringify({exact_checks:ncheck}));
