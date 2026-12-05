// Exact walks on small tori with signed-permutation SO(3) adjoint links and AP signs.
const assert=require('node:assert/strict');
let assertions=0, seed=532;const rand=k=>(seed=(48271*seed)%2147483647)%k;
const ident=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1:0));
const blank=n=>Array.from({length:n},()=>new Array(n).fill(0));
function prod(A,B){const n=A.length,R=blank(n);for(let i=0;i<n;i++)for(let k=0;k<n;k++)if(A[i][k])for(let j=0;j<n;j++)if(B[k][j])R[i][j]+=A[i][k]*B[k][j];return R;}
const tr=A=>A.reduce((s,r,i)=>s+r[i],0);
const T=A=>A.map((_,i)=>A.map((r,j)=>r[i]));
for(const L of [2,3,4])for(let rep=0;rep<36;rep++){
 const n=L*L,G=blank(n*3),F=blank(n);
 for(let k=0;k<2;k++){
  const S=blank(n*3);
  for(let x=0;x<L;x++)for(let y=0;y<L;y++){
   const i=x+L*y,j=k===0?(x+1)%L+L*y:x+L*((y+1)%L);
   const spin=k===1&&y===L-1?-1:1,p=[0,1,2];
   for(let l=2;l>0;l--){const v=rand(l+1);[p[l],p[v]]=[p[v],p[l]];}
   const par=p.reduce((s,t,i)=>s+p.slice(i+1).filter(z=>z<t).length,0)%2?-1:1;
   const h=[rand(2)?1:-1,rand(2)?1:-1];h.push(par*h[0]*h[1]);
   for(let u=0;u<3;u++){S[3*i+u][3*j+p[u]]=spin*h[u];G[3*i+u][3*j+p[u]]+=spin*h[u];G[3*j+p[u]][3*i+u]+=spin*h[u];}
   F[i][j]++;F[j][i]++;
  }
  const I=ident(n*3),V=prod(S,T(S));for(let i=0;i<n*3;i++)for(let j=0;j<n*3;j++){assert.equal(V[i][j],I[i][j]);assertions++;}
 }
 let gf=ident(n*3),ff=ident(n);
 for(let k=0;k<=9;k++){
  assert(Math.abs(tr(gf))<=3*tr(ff));assertions++;
  gf=prod(gf,G);ff=prod(ff,F);
 }
}
console.log({assertions});
