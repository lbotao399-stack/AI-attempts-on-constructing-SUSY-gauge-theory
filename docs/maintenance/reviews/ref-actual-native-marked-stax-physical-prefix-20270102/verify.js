// Independent finite coefficient diagnostic, modular scalar analogue.
const p=1000003n, mod=x=>(x%p+p)%p;
function pow(a,n){let q=1n;while(n){if(n&1n)q=mod(q*a);a=mod(a*a);n>>=1n}return q}
const inv=x=>pow(BigInt(x),p-2n);
const N=7,M=3;
function conv(a,b){const c=Array.from({length:N+1},()=>0n); for(let i=0;i<=N;i++)for(let j=0;j<=N-i;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return c}
function fit(f,k){const q=f.map(v=>[v,...Array(N).fill(0n)]); for(let n=0;n<N;n++)for(let x=0;x<M;x++){let a=q[x],b=q[(x+1)%M]; q[x][n+1]=mod(inv(n+1)*k[x]*(conv(a,b)[n]+a[n]+(n===0?1n:0n)));}return q}
function tangent(f,h,k){const q=fit(f,k),d=h.map(v=>[v,...Array(N).fill(0n)]); for(let n=0;n<N;n++)for(let x=0;x<M;x++){let y=(x+1)%M; d[x][n+1]=mod(inv(n+1)*k[x]*(conv(d[x],q[y])[n]+conv(q[x],d[y])[n]+d[x][n]));}return d}
let checks=0;
for(let seed=1;seed<=48;seed++){let f=[1n,2n,3n].map(x=>x*BigInt(seed)),h=[4n,5n,6n].map(x=>x+BigInt(seed)),k=[2n,3n,4n];let d=tangent(f,h,k);
// For coefficient n≤7, parameter degree≤n+1≤8. Recover derivative by interpolation from 9 actual evaluations.
let vals=[];for(let z=0;z<=8;z++) vals.push(fit(f.map((x,i)=>x+BigInt(z)*h[i]),k));
let weights=[];for(let z=0;z<=8;z++){let a=[1n];let den=1n;for(let j=0;j<=8;j++)if(z!==j){let b=Array(a.length+1).fill(0n);for(let i=0;i<a.length;i++){b[i]=mod(b[i]-BigInt(j)*a[i]);b[i+1]=mod(b[i+1]+a[i]);}a=b;den=mod(den*BigInt(z-j));}weights[z]=mod(a[1]*inv(den));}
for(let x=0;x<M;x++)for(let n=0;n<=N;n++){let got=mod(vals.reduce((s,q,z)=>s+weights[z]*q[x][n],0n));if(got!==d[x][n])throw Error("mismatch");checks++;}
}
console.log(checks+" finite coefficient derivative comparisons passed");
