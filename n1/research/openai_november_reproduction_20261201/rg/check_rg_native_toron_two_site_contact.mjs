const P=1009n,mod=x=>(x%P+P)%P;
function pow(a,n){let z=1n;for(;n;n>>=1n,a=mod(a*a))if(n&1n)z=mod(z*a);return z}
const inv=a=>pow(mod(a),P-2n);
function solve(A){for(let j=0;j<A.length;j++){let k=j;while(k<A.length&&!A[k][j])k++;if(k===A.length)return null;[A[j],A[k]]=[A[k],A[j]];const w=inv(A[j][j]);A[j]=A[j].map(x=>mod(w*x));for(let k=0;k<A.length;k++)if(k!==j&&A[k][j]){let s=A[k][j];A[k]=A[k].map((x,l)=>mod(x-s*A[j][l]));}}return A.map(a=>a.at(-1));}
let checks=0;
for(const N of [6,12,18,24])for(let a=2n;a<=35n;a++)for(const e of [1n,-1n]){
 const An=pow(a,BigInt(N)),den=mod(1n-e*An),root=mod(inv(a)-a); if(!den||!root)continue;
 const A=Array.from({length:N},(_,i)=>{const row=Array(N+1).fill(0n);row[i]=mod(a+inv(a));for(const j of [i-1,i+1])row[(j+N)%N]=mod(row[(j+N)%N]-(j<0||j>=N?e:1n));row[N]=i===0?1n:0n;return row});
 const K=solve(A), h=N/2, t=pow(a,BigInt(h)),value=mod(t*(1n+e)*inv(root*den)),derivative=mod(t*(1n-e)*inv(2n*den));
 if(K[h]!==value||mod((K[h-1]-K[h+1])*inv(2n))!==derivative)throw Error('image-versus-direct axial solve');
 checks+=2;
}
console.log(checks);
