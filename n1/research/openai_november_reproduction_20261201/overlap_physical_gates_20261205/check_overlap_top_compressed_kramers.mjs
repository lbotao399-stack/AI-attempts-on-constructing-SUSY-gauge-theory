// Node.js. Exact integer check of actual linear-algebra symmetries used by the theorem.
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
const zero=(n,m=n)=>Array.from({length:n},()=>Array(m).fill(0n));
const tr=A=>A[0].map((_,j)=>A.map(x=>x[j]));
const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,i)=>s+x*B[i][j],0n)));
const eq=(A,B)=>A.every((r,i)=>r.every((v,j)=>v===B[i][j]));
function det(A){A=A.map(r=>r.slice());let s=1n,d=1n;for(let i=0;i<A.length-1;i++){let p=i;while(p<A.length&&A[p][i]===0n)p++;if(p===A.length)return 0n;if(p!==i){[A[p],A[i]]=[A[i],A[p]];s=-s}const x=A[i][i];for(let j=i+1;j<A.length;j++)for(let k=i+1;k<A.length;k++)A[j][k]=(x*A[j][k]-A[j][i]*A[i][k])/d;d=x;}return s*A.at(-1).at(-1)}
const C=zero(8),gamma=I(8);for(let i=0;i<8;i+=2){C[i][i+1]=1n;C[i+1][i]=-1n;if(i>=4)gamma[i][i]=gamma[i+1][i+1]=-1n}
let seed=7n;const r=()=>{seed=(seed*48271n)%2147483647n;return seed%13n-6n};let count=0;
const ck=x=>{if(!x)throw new Error("exact replay failed");count++};
for(let n=0;n<500;n++){
const L=zero(4), K=zero(8);
for(let i=0;i<4;i+=2)for(let j=0;j<4;j+=2){const a=r(),b=r();L[i][j]=L[i+1][j+1]=a;L[i][j+1]=b;L[i+1][j]=-b}
for(let i=0;i<4;i++)for(let j=0;j<4;j++)K[i+4][j]=K[j][i+4]=L[i][j];
ck(eq(mul(tr(K),C),mul(C,K)));ck(eq(mul(mul(gamma,K),gamma),K.map(row=>row.map(x=>-x))));
const M=mul(tr(L),L),T=M[0][0]+M[2][2],D=M[0][0]*M[2][2]-M[0][2]**2n-M[0][3]**2n;
const q=BigInt(2+n%11),t=BigInt(1+n%7),q2=q*q,t2=t*t;
const A=M.map((row,i)=>row.map((x,j)=>(i===j?q2:0n)+t2*x));
ck(det(A)===(q2*q2+q2*t2*T+t2*t2*D)**2n);
const S=mul(K,K).map((row,i)=>row.map((x,j)=>(i===j?q2:0n)+t2*x));
ck(det(S)===det(A)**2n);
}
console.log(count+" exact integer checks");
