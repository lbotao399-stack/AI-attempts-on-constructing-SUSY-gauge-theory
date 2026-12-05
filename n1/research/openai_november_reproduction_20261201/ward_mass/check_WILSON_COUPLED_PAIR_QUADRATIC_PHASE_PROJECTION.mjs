// Exact structural replay for native coupled pair phase projection.
// Optional argv[2] is the directed AP row norm certificate JSON.
import {readFileSync} from 'node:fs';
const p=1000000007n,M=x=>(x%p+p)%p;
const pw=(a,n)=>{let z=1n;for(;n;n>>=1){if(n&1)z=M(z*a);a=M(a*a)}return z};
const memo=f=>{let m=new Map;return (...a)=>{let k=a.join(',');if(!m.has(k))m.set(k,f(...a));return m.get(k)}};
const inv=memo(x=>pw(M(x),Number(p-2n))),R=memo((a,b)=>M(BigInt(a)*inv(BigInt(b))));
const f=memo(n=>n===0?1n:BigInt(n)*f(n-1));const df=memo(n=>n<=0?1n:BigInt(n)*df(n-2));
const poch=(num,n)=>Array.from({length:n},(_,j)=>BigInt(num+2*j)).reduce((a,b)=>a*b,1n);
const sphere=memo((...e)=> e.some(x=>x%2)?0n:R(e.reduce((a,b)=>a*df(b-1),1n),Array.from({length:e.reduce((a,b)=>a+b,0)/2},(_,j)=>BigInt(e.length+2*j)).reduce((a,b)=>a*b,1n)));
const beta=memo((a,d)=>a%2?0n:R(poch(1,a/2)*poch(3,d),poch(4,a/2+d)));
const H=4,L=5,J=4,tau=3n,h1=5n,h2=7n;
const coeff=(h,n)=>R(h**BigInt(n),f(n));
const tilted=memo((h,a,d)=>M(Array.from({length:H+1},(_,i)=>coeff(h,i)*beta(a+i,d)).reduce((a,b)=>a+b,0n)));
const shifted=memo((h,a,...v)=>M(Array.from({length:H+1},(_,i)=>coeff(h,i)*sphere(a+i,...v)).reduce((a,b)=>a+b,0n)));
const cr=l=>Array.from({length:l+1},(_,a)=>Array.from({length:l-a+1},(_,b)=>[a,b,l-a-b])).flat();
const G=memo((l,...e)=>M(cr(l).reduce((s,k)=>s+R(f(l),k.reduce((a,b)=>a*f(b),1n))*sphere(...k.map((u,i)=>u+e[i]))*sphere(...k.map((u,i)=>u+e[i+3])),0n)));
function primary(A,B){
 let out=0n;const [a,...a0]=A,[b,...b0]=B, u=a0.reduce((a,b)=>a+b,0),v=b0.reduce((a,b)=>a+b,0);
 for(let j=0;j<=J;j++)for(let l=0;l<=L;l++){
  const g=G(l,...a0,...b0);if(!g)continue;
  if((u+l)%2||(v+l)%2)throw Error('noninteger degree');
  out=M(out+coeff(tau,j)*coeff(tau,l)*g*tilted(h1,a+j,(u+l)/2)*tilted(h2,b+j,(v+l)/2));
 }return out;
}
function reference(A,B){
 const [a,...a0]=A,[b,...b0]=B;
 let out=0n;
 for(let j=0;j<=J;j++)for(let l=0;l<=L;l++)for(const k of cr(l)){
   const c=R(tau**BigInt(j+l),f(j)*k.reduce((a,b)=>a*f(b),1n));
   out=M(out+c*shifted(h1,a+j,...a0.map((v,i)=>v+k[i]))*shifted(h2,b+j,...b0.map((v,i)=>v+k[i])));
 }return out;
}
let monomialChecks=0,nonzero=0;
for(let seed=0;seed<3072;seed++){
 const ex=(s,k)=>Array.from({length:4},(_,i)=>((s*([11,13,23,29][i])+i*k+k*k+(s>>((i+1)*2)))%5));
 let A=ex(seed,7),B=ex(seed+311,13);
 if(A.reduce((a,b)=>a+b,0)%2)A[0]++;
 if(B.reduce((a,b)=>a+b,0)%2)B[0]++;
 if(A.reduce((a,b)=>a+b,0)>12||B.reduce((a,b)=>a+b,0)>12)continue;
 const x=primary(A,B),y=reference(A,B);if(x!==y)throw Error('coupled degree-12 moments');
 monomialChecks++;if(x)nonzero++;
}
// Box Gram over all 27 raw phase features.
const z=new Array(6).fill(0),features=[];
for(let i=0;i<6;i++){const a=z.slice();a[i]++;features.push(a);}
for(let i=0;i<6;i++)for(let j=i;j<6;j++){const a=z.slice();a[i]++;a[j]++;features.push(a)}
const U=a=>a.some(x=>x%2)?0n:a.reduce((m,k)=>M(m*inv(BigInt(k+1))),1n);
let gramChecks=0;
for(let i=0;i<27;i++)for(let j=0;j<27;j++){
 const a=features[i],b=features[j],g=M(U(a.map((x,k)=>x+b[k]))-U(a)*U(b));
 const expect=i!==j?0n:i<6?R(1,3):a.includes(2)?R(4,45):R(1,9);
 if(g!==expect)throw Error('box Gram');gramChecks++;
}
if(!(15n*64n>3n*256n))throw Error('phase box radius'); // (sqrt 15 /16)^2 > (sqrt 3 /8)^2
let apChecks=0;
if(process.argv[2]){
 const x=JSON.parse(readFileSync(process.argv[2],'utf8')),S=BigInt(x.scale);
 for(let i=0;i<8;i++){const yy=BigInt(x.raw[i][1]);if(yy*1000n>=201n*S)throw Error('AP row cap');apChecks++;}
}
console.log({monomialChecks,nonzero,gramChecks,apChecks,scope:'structural high-degree moment identities and directed AP bound; not an unrestricted Ward run'});
