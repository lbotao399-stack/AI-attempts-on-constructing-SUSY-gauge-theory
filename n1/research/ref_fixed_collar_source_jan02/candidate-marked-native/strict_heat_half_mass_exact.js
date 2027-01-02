// Independent exact CAR-vs-Pf paired half-mass diagnostic; node or modern JS.
// This checks the algebraic identity on 36 deterministic integer cases (d=4,6,8).
let seed=987654321n;
function rand(n){seed=(1664525n*seed+1013904223n)%4294967296n;return Number(seed%BigInt(n))}
function pop(x){let k=0;while(x){k+=x&1;x>>=1}return k}
function pf(A,is){if(!is.length)return 1n;if(is.length%2)return 0n;let s=0n;for(let j=1;j<is.length;j++){const rest=is.slice(1).filter((_,k)=>k!==j-1);s+=(j%2?1n:-1n)*A[is[0]][is[j]]*pf(A,rest)}return s}
function applyL(v,i){const p=i^1,sg=i%2?-1n:1n,w=Array(v.length).fill(0n);for(let k=0;k<v.length;k++)if(v[k]){let a=1<<i,b=1<<p;if(k&a)w[k^a]+=v[k]*(pop(k&(a-1))%2?-1n:1n);if(!(k&b))w[k^b]+=sg*v[k]*(pop(k&(b-1))%2?-1n:1n)}return w}
let ok=0;
for(let np of [2,3,4])for(let z=0;z<12;z++){
let d=2*np,nu=Math.floor(np/2),B=Array.from({length:np},()=>Array.from({length:np},()=>BigInt(rand(7)-3)));
let K0=Array.from({length:np},(_,i)=>Array.from({length:np},(_,j)=>B[i].reduce((s,v,k)=>s+v*B[j][k],i===j?1n:0n)));
let A=Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>((i%2)!==(j%2)?(i%2?-1n:1n)*K0[i>>1][j>>1]:0n)));
let ket=Array.from({length:1<<d},(_,i)=>pf(A,Array.from({length:d},(_,k)=>k).filter(k=>(i>>k)&1)));
let m=BigInt(1+rand(5)),den=7n;
for(let i=0;i<np;i++){let v=applyL(applyL(ket,2*i+1),2*i);let sign=i<nu?-m:m;ket=ket.map((x,k)=>den*x+sign*v[k]);}
let actual=ket[(1<<(2*nu))-1];
let ps=Array.from({length:np},(_,i)=>i<nu?den-m:-m),vs=Array.from({length:np},(_,i)=>i<nu?-m:den-m),Q=ps.reduce((s,x)=>s*(x<0?-x:x),1n);
let Aq=A.map((r,i)=>r.map((x,j)=>Q*x+((i>>1)===(j>>1)&&i%2!==j%2?(i%2?-1n:1n)*(Q/ps[i>>1])*vs[i>>1]:0n)));
let lhs=actual*Q**BigInt(np),rhs=ps.reduce((s,x)=>s*x,1n)*pf(Aq,Array.from({length:d},(_,i)=>i));
if(lhs!==rhs)throw Error("exact CAR versus Pfaffian mismatch");
ok++;
}
console.log("exact Fock versus Pfaffian checks: "+ok+" PASS");
