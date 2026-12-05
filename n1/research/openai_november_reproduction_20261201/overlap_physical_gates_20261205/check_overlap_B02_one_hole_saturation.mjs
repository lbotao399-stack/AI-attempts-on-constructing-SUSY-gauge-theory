// Canonical order theta_0..theta_{d-1}, psi_0..psi_{d-1}.
const pop=n=>n?1+pop(n&(n-1)):0;
function mul(p,q){const z=new Map(); for(const [a,x] of p)for(const [b,y] of q) if(!(a&b)){let s=0;for(let j=0;(1<<j)<=b;j++)if(b&(1<<j))s+=pop(a>>>(j+1));const c=a|b;z.set(c,(z.get(c)||0n)+(s%2?-x*y:x*y));} return z;}
const mono=(a,b=1n)=>new Map([[a,b]]), fact=n=>n?BigInt(n)*fact(n-1):1n;
function add(p,q){for(const [m,v]of q)p.set(m,(p.get(m)||0n)+v);return p;}
function expQuad(K){const n=K.length;let B=new Map();for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)B.set((1<<i)|(1<<j),K[i][j]);let result=mono(0),power=mono(0);for(let k=1;k<=n/2;k++){power=mul(power,B);add(result,new Map([...power].map(([m,v])=>[m,v/fact(k)])));}return result;}
let checks=0;for(const d of [2,4,6])for(let k=0;k<48;k++){const n=2*d,F=(1<<n)-1, K=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i<j?BigInt((k*(13+i)+i*i+7*j+i*j)%19-9):0n));if(k%4===0){for(let i=0;i<n-1;i++)K[i][n-1]=0n;}const E=expQuad(K);for(let i=0;i<d;i++)for(let j=0;j<d;j++){const a=((1<<d)-1)^(1<<i), b=(((1<<d)-1)^(1<<j))<<d;
// Right complement coefficients so O_minus theta_i=vol_minus and O_plus psi_j=vol_plus.
const u=mono(a,(d-1-i)%2?-1n:1n),v=mono(b,(d-1-j)%2?-1n:1n);
if((mul(mul(u,v),E).get(F)||0n)!==-K[i][d+j])throw Error('one-hole sign');
if((mul(mono(F),E).get(F)||0n)!==1n)throw Error('zero-hole saturation'); checks+=2;}}
console.log(checks);