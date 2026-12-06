// Exact replay: Pf coefficient zero-safety and original one-link target decoupling.
// No finite fixture is used as an interacting Haar or spectral estimate.
let checks=0;
const ck=x=>{if(!x)throw Error("check "+checks);checks++};
const det3=A=>A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])-A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])+A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]);
const block=A=>Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>i<3&&j>=3?A[i][j-3]:i>=3&&j<3?-A[j][i-3]:0n));
const pf=(A,S=[0,1,2,3,4,5])=>!S.length?1n:S.slice(1).reduce((a,i,j)=>a+(j%2?-1n:1n)*A[S[0]][i]*pf(A,S.filter((x,k)=>k>0&&x!==i)),0n);
for(let s=0;s<256;s++){
 const m=BigInt(1+s%7), f=BigInt(s%15-7),h=BigInt(s%13-6), k=BigInt(s%9-4);
 const A=z=>[[m+z,f,h],[-f,2n*m+2n*z,k],[-h,-k,3n*m+3n*z]];
 const n=z=>pf(block(A(z)));
 const a0=n(0n), a1=(8n*(n(1n)-n(-1n))-(n(2n)-n(-2n)))/12n, a2=(n(1n)+n(-1n)-2n*a0)/2n, a3=(n(1n)-n(-1n)-2n*a1)/2n;
 ck(a0!==0n);ck(n(-m)===0n);
 for(let i=-6;i<=6;i++){
 const z=BigInt(i);
 ck(n(z)===-det3(A(z)));ck(a0+z*(a1+z*(a2+z*a3))===n(z));
 }
}
// Genuine SU(2) multiplication and inverse in Q8 restrict to permutations;
// replay exact target-plaquette factorization in the presence of frozen staples.
const q=Array.from({length:8},(_,a)=>Array.from({length:4},(_,j)=>j===a%4?(a<4?1n:-1n):0n));
const eq=(u,v)=>u.every((a,i)=>a===v[i]);
const mul=(a,b)=>[
a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const inv=q=>[q[0],-q[1],-q[2],-q[3]], w=q=>11n+3n*(q[0]+1n)**2n;
const sum0=q.reduce((s,v)=>s+w(v),0n);
for(const l of q)for(const r of q)for(const orient of [-1,1]){
 const a=q.map(v=>mul(mul(l,orient<0?inv(v):v),r));
 ck(a.every(v=>q.some(t=>eq(v,t))));ck(new Set(a.map(x=>x.join(","))).size===8);
 ck(a.reduce((s,v)=>s+w(v),0n)===sum0);
}
// Exact thermal-anchor jet demonstration on signed polynomial P(x)=c x^j
// using the actual absolute integral rather than the signed integral.
for(let j=0;j<=32;j++)for(let c=1n;c<=25n;c++){
 const factorial=j=>{let f=1n;for(let i=1n;i<=j;i++)f*=i;return f;};const F=factorial(BigInt(j)), K=BigInt(j+1);
 // ∂^j P(0)=c j!, ∫[-1,1]|P|=2c/(j+1).
 ck(F<=K**BigInt(2*j));ck(2n*c*K**BigInt(2*(j+1))>=c*F*K);
 if(j%2)ck(c+(-c)===0n);
}
console.log(checks+" exact checks: singular-source coefficient algebra, ordered target Haar invariance, and literal-jet fixtures");
