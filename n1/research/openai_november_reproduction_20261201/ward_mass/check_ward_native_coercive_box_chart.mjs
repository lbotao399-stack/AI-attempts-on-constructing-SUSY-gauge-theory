// Exact geometry, signed seam, and oriented prefactor controls (no physical sign estimate).
import assert from 'node:assert/strict';
let tests=0;
const ck=x=>{assert(x);tests++};
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const trans=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0n)));
const tr=A=>A.reduce((s,r,i)=>s+r[i],0n);
const det=A=>!A.length?1n:A[0].reduce((s,x,j)=>s+(j&1?-1n:1n)*x*det(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n);
const pf=A=>!A.length?1n:A[0].reduce((s,x,j)=>j?s+(j&1?1n:-1n)*x*pf(A.slice(1).filter((_,i)=>i!==j-1).map(r=>r.filter((_,k)=>k&&k!==j))):s,0n);
const parity=x=>{let y=0;for(;x;x>>=1)y^=x&1;return y};
for(let d=1;d<=4;d++){
 const n=1<<d,F=mat(n,(i,j)=>BigInt(i===j?d:parity(i^j)&&((i^j)&((i^j)-1))===0?-1:0));
 const V=mat(n,(i,j)=>parity(i&j)?-1n:1n),S=mul(trans(V),mul(F,V));
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)ck(S[i][j]===BigInt(i===j?Array.from({length:d},(_,k)=>i>>k&1).reduce((a,b)=>a+b)*2*n:0));
}
for(let N=3;N<=13;N++){
 const sign=(x)=>x===N-1?-1n:1n, edge=(f,x)=>(f[x]-sign(x)*f[(x+1)%N])**2n;
 for(let z=0;z<64;z++){
  const f=Array.from({length:N},(_,x)=>BigInt(((z+3)*x*x+z*x+11)%29-14));
  let full=0n,inside=0n;
  for(let x=0;x<N;x++){
   full+=edge(f,x);
   if(x%2===0&&x+1<N)inside+=edge(f,x);
  }
  ck(full>=inside);
 }
}
for(let h of [-1n,1n]){
 const W=[[1n,-h],[-h,1n]],v=[[1n],[-h]],z=[[1n],[h]];
 ck(mul(W,v).every((r,i)=>r[0]===2n*v[i][0]));
 ck(mul(W,z).every(r=>r[0]===0n));
}
const C=[[0n,0n,1n,0n],[0n,0n,0n,1n],[-1n,0n,0n,0n],[0n,-1n,0n,0n]];
for(let x=-9n;x<=9n;x++)for(let y=-9n;y<=9n;y++){
 const S=[[16n,x],[x,18n]],B=[[0n,y],[-y,0n]];
 for(let k=0n;k<=5n;k++){
  const D=mat(4,(i,j)=>k*(Math.floor(i/2)===Math.floor(j/2)?S[i%2][j%2]:B[i%2][j%2])+(i===j?5n-k:0n));
  const M=mul(C,D);
  ck(M.every((r,i)=>r.every((v,j)=>v===-M[j][i])));
  ck(pf(M)*pf(C)>0n);
  ck(det(D)*pf(C)**2n===pf(M)**2n);
 }
}
console.log(tests+' exact native box-gap, AP seam and Pfaffian orientation identities');
