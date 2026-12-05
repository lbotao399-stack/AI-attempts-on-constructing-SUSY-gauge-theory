// Exact direct exterior and body-path replays; no external dependencies.
let checks=0;
const ck=q=>{if(!q)throw Error("check "+checks);checks++;};
let z=9723n;
function rand(){z=(48271n*z)%2147483647n;return z%19n-9n;}
const mats=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(f(i,j))));
const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,v,i)=>s+v*B[i][j],0n)));
const sign=(a,b)=>{let k=0;while(a){let d=a&-a;a^=d;let v=b&(d-1);while(v){v&=v-1;k++;}}return k%2?-1n:1n;};
const poly=(n)=>Array(1<<n).fill(0n);
function pm(A,B){let C=A.map(()=>0n);for(let a=0;a<A.length;a++)if(A[a])for(let b=0;b<B.length;b++)if(B[b]&&!(a&b))C[a|b]+=A[a]*B[b]*sign(a,b);return C;}
function pd(a,A){let C=A.map(()=>0n),v=1<<a;for(let k=0;k<A.length;k++)if(k&v)C[k^v]=A[k]*sign(v,k^v);return C;}
function grade2(M){let C=poly(M.length);for(let a=0;a<M.length;a++)for(let b=a+1;b<M.length;b++)C[(1<<a)|(1<<b)]=M[a][b];return C;}
function lap(J,A){let C=A.map(()=>0n);for(let a=0;a<J.length;a++)for(let b=a+1;b<J.length;b++){let D=pd(b,pd(a,A));for(let i=0;i<C.length;i++)C[i]+=J[a][b]*D[i];}return C;}
for(let r=0;r<250;r++) {
  function skew(){let M=mats(6,()=>0);for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){M[i][j]=rand();M[j][i]=-M[i][j];}return M;}
  const K=skew(),J=skew(),S=grade2(K),t=lap(J,S)[0];
  const out=lap(J,pm(S,S)), target=grade2(mul(mul(K,J),K));
  target.forEach((v,j)=>ck(out[j]-2n*t*S[j]===2n*v));
}
for(let n of [2,4]){
  const up=(a)=>1<<a, lo=(1<<n)-1;let E=poly(2*n);E[0]=1n;
  for(let i=0;i<n;i++){let y=poly(2*n);y[0]=1n;y[up(i)|up(n+i)]=-1n;E=pm(E,y);}
  function fourier(A){return pm(E,A).map((x,j)=>(j&lo)===lo?x:0n);}
  for(let mask=0;mask<=lo;mask++){
    let F=poly(2*n);F[mask]=1n;
    for(let i=0;i<n;i++){
      let eta=poly(2*n);eta[up(n+i)]=1n;
      let G=fourier(pd(i,F)), H=pm(eta,fourier(F));
      G.forEach((v,j)=>ck(v===H[j]));
    }
  }
}
function padd(A,B,c=1n){let R=A.slice();for(let i=0;i<B.length;i++)R[i]=(R[i]??0n)+c*B[i];return R;}
function times(A,B){let R=[];for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)R[i+j]=(R[i+j]??0n)+A[i]*B[j];return R;}
function pf(A,idx){
 if(!idx.length)return [1n];let v=[];const i=idx[0];for(let j=1;j<idx.length;j++)v=padd(v,times(A[i][idx[j]],pf(A,idx.filter((_,k)=>k!==0&&k!==j))),j%2?1n:-1n);return v;
}
const choices=[[0,0],[25,0],[16,12],[9,-12]];
const C=mats(8,(i,j)=>i%2===0&&j===i+1?1:i%2===1&&j===i-1?-1:0);
for(const [ix,[d1,e1]] of choices.entries())for(const [iy,[d2,e2]] of choices.entries())for(const mode of [0,1])for(const b of [3n,9n]){
 const D=mats(8,(i,j)=>{
  if((i<4)!==(j<4))return 0;
  const d=i<4?d1:d2,e=i<4?e1:e2;
  if(i===j)return d;
  const f=i%2===0?e:-e;
  if(i%4<2&&j===i+2)return f;
  return i%4>=2&&j===i-2?-f:0;
 });
 const P=mats(8,(i,j)=>{
  if(mode===0)return i===j&&i<4?25:0;
  if(i===j)return i<4?9:16;
  return i%4===j%4?12:0;
 });
 const CD=mul(C,D),CP=mul(C,P),u=54n/b;
 const A=CD.map((row,i)=>row.map((v,j)=>[u*CP[i][j],v]));
 const F=pf(A,[0,1,2,3,4,5,6,7]);
 ck(F[0]===0n&&F[1]===0n);
 const coverage=mode===0?iy!==0:ix!==0||iy!==0;
 for(let t=1n;t<=45n;t++){
  const w=t-u;
  const result=F.slice(2).reduceRight((prod,a)=>prod*w+a,0n);
  ck(coverage?result>0n:result===0n);
 }
}
console.log(JSON.stringify({exact_checks:checks}));
