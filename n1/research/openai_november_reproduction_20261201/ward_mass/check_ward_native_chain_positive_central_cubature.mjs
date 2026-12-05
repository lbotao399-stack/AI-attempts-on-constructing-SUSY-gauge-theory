// Node >= 18. Independent exact central elimination and rational radial tail checks.
const p=1000000007n, m=x=>(x%p+p)%p;
const memo=f=>{const c=new Map;return (...a)=>{const k=a.join(',');if(!c.has(k))c.set(k,f(...a));return c.get(k)}};
const pow=memo((a,n)=>{a=BigInt(a);let z=1n;while(n){if(n&1)z=m(z*a);a=m(a*a);n>>=1}return z});
const inv=x=>pow(x,Number(p-2n)), r=memo((a,b)=>m(BigInt(a)*inv(BigInt(b))));
const f=memo(n=>n===0?1n:BigInt(n)*f(n-1)), C=memo((n,k)=>r(f(n),f(k)*f(n-k)));
const df=n=>{let z=1n;for(;n>0;n-=2)z*=BigInt(n);return z};
const sphere=memo((...e)=> e.some(x=>x%2)?0n:r(e.reduce((s,k)=>s*df(k-1),1n), Array.from({length:e.reduce((s,k)=>s+k,0)/2},(_,j)=>BigInt(e.length+2*j)).reduce((a,b)=>a*b,1n)));
const Z=memo((n,k)=>r(1n,4n**BigInt(n+k)*f(n)*f(n+k+1)));
const target={88:15,96:20,104:26,112:32};
for(let M of [88,96,104,112]){
 const U=2025n,D=f(M+1)*f(M+2);
 const sm=Array.from({length:M+1},(_,n)=>{let d=f(n)*f(n+1);if(D%d)throw Error('denominator');return U**BigInt(n)*(D/d)}).reduce((a,b)=>a+b,0n);
 const d=BigInt((M+2)*(M+3));
 if(d<2n*U || U**BigInt(M+1)*d*10n**BigInt(target[M])>=sm*(d-U))throw Error('tail certificate');
}
// e^(1/8),e^(1/4) < 3/2 by the geometric majorant; next ratio <= 1/2.
if(3n*10n**28n>=4n**13n*f(13)*f(14)) throw Error('transverse tail certificate');
const M=5,H=6,til=3,t0=7,t1=5;
const radial=memo(k=>Array.from({length:M+1},(_,j)=>m(Array.from({length:M-j+1},(_,n)=>m(Z(n+j,k)*C(n+j,j)*pow(t0,n)*pow(t1,j))).reduce((a,b)=>a+b,0n))));
const E=Array.from({length:H+1},(_,c)=>r(pow(til,c),f(c)));
function direct(e,k,l){
 let out=0n;
 for(let a=0;a<=M;a++)for(let b=0;b<=M;b++)for(let i=0;i<=a;i++)for(let j=0;j<=b;j++){
  const d=m(Z(a,k)*Z(b,l)*C(a,i)*C(b,j)*pow(t0,a+b-i-j)*pow(t1,i+j));
  for(let c=0;c<=H;c++)out=m(out+d*E[c]*sphere(e[0]+i+j+c,...e.slice(1)));
 }return out;
}
function folded(e,k,l){
 if(e.slice(1).some(x=>x%2))return 0n;
 const n=e.slice(1).reduce((a,b)=>a+b,0)/2, angular=sphere(...e.slice(1)), A=radial(k),B=radial(l);let out=0n;
 for(let i=0;i<=M;i++)for(let j=0;j<=M;j++)for(let b=0;b<=n;b++)for(let c=0;c<=H;c++)
  out=m(out+angular*A[i]*B[j]*C(n,b)*BigInt((-1)**b)*E[c]*sphere(e[0]+i+j+2*b+c,0,0,0));
 return out;
}
let checks=0, nonzero=0;
for(let a=0;a<=4;a++)for(let b=0;b<=4;b++)for(let c=0;c<=3;c++)for(let d=0;d<=3;d++){
 const e=[a,b,c,d]; if(e.reduce((a,b)=>a+b,0)>12)continue;
 for(const [k,l] of [[0,0],[0,4],[2,3],[4,4]]){
  const x=direct(e,k,l),y=folded(e,k,l);
  if(x!==y)throw Error('central moment '+e+' '+k+','+l);
  checks++;if(x)nonzero++;
 }
}
// Explicit second-kind Chebyshev quadrature: finite-field root-of-unity exactness.
{
 const L=260,V=120n,D=f(L+1),rho=BigInt(L+2);
 const sm=Array.from({length:L+1},(_,j)=>V**BigInt(j)*(D/f(j))).reduce((a,b)=>a+b,0n);
 if(V**BigInt(L+1)*rho*10n**28n>=sm*(rho-V))throw Error('axial exponential relative tail');
}
function prime(p){for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
let scalarChecks=0;
for(const n of [1,2,31,111,241,253]){
 const L=2*(n+1);let q=L+1;while(!prime(q))q+=L;
 const mod=x=>(x%q+q)%q;
 function exp(a,j){let b=1;while(j){if(j&1)b=mod(b*a);a=mod(a*a);j>>=1}return b}
 const isroot=x=>exp(x,L)===1&&Array.from({length:L-1},(_,j)=>j+1).every(j=>exp(x,j)!==1);
 let x=2;while(!isroot(x)&&x<q)x++;if(x===q)throw Error('no primitive root');
 const half=exp(2,q-2), norm=exp(n+1,q-2), c=Array.from({length:L},(_,i)=>mod((exp(x,i)+exp(x,L-i))*half));
 const nodes=Array.from({length:n},(_,i)=>[c[i+1],mod((1-c[2*(i+1)])*norm),1]);
 let even=1;
 for(let j=0;j<=2*n-1;j++){
  if(j&&j%2===0)even=mod(even*(j-1)*exp(j+2,q-2));
  if(mod(nodes.reduce((a,[_s,w,a0])=>a+w*a0,0))!==(j%2?0:even))throw Error('scalar Gaussian order '+n+'/'+j);
  scalarChecks++;
  for(const a of nodes)a[2]=mod(a[2]*a[0]);
 }
}
console.log({checks,nonzero,scalarChecks,exactRationalRelativeTailOrders:target,transverseTaylorTailBelow:'1e-28 at U=1, J=12',scope:'aligned central rule; no native row/sign evaluated'});