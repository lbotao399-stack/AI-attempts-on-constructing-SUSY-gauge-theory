const eps=(i,j,k)=>i===j||j===k||i===k?0n:((i-j)*(j-k)*(i-k)<0?1n:-1n);
const T=Array.from({length:3},(_,a)=>Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>eps(i,a,j))));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((v,x,k)=>v+x*B[k][j],0n)));
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const bit=(x,j)=>(x>>j)&1;
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
let n=0;
for(let s=0;s<37;s++){
let M=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>BigInt((3*s+i*i+7*i*j+11*j)%17-8)));
let C=Array.from({length:3},()=>[0n,0n,0n]);for(const A of T){let Z=mul(mul(A,M),A);for(let i=0;i<3;i++)for(let j=0;j<3;j++)C[i][j]+=Z[i][j];}
let trace=M[0][0]+M[1][1]+M[2][2];for(let i=0;i<3;i++)for(let j=0;j<3;j++){if(C[i][j]!==M[j][i]-(i===j?trace:0n))throw Error('adjoint color');n++;}
 const f=Array.from({length:8},(_,x)=>BigInt((s+3*x*x+7*s*x*x)%19-9)); const tot=f.reduce((a,b)=>a+b,0n);for(let x=0;x<8;x++)f[x]=8n*f[x]-tot;
 const cov=Array(8).fill(0n);for(const p of perms)for(let t=0;t<8;t++)for(let x=0;x<8;x++){
  let q=p.reduce((a,i,j)=>a+(bit(x,i)<<j),0);cov[x]+=f[t]*f[t^q]; }
 const F=Array(8).fill(0n);for(let q=0;q<8;q++)for(let x=0;x<8;x++){let z=bit(x&q,0)^bit(x&q,1)^bit(x&q,2);F[q]+=(z?-1n:1n)*cov[x];}
 if(F[0]!==0n||F.some(v=>v<0n)||F[1]!==F[2]||F[1]!==F[4]||F[3]!==F[5]||F[3]!==F[6])throw Error('three covariance shells');n+=8;
 const P=perms[s%6],O=P.map(x=>Array.from({length:3},(_,j)=>x===j?1n:0n)), S=[[3n,1n,0n],[1n,3n,0n],[0n,0n,2n]], A=mul(O,S), R=mul(tr(A),A), S2=mul(S,S);
 if(R.some((r,i)=>r.some((x,j)=>x!==S2[i][j])))throw Error('weighted shift polar');n++;
}
console.log(n);
