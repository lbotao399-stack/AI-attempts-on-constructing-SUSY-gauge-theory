import assert from 'node:assert/strict';
const M=1009, f=x=>((x%M)+M)%M;
const ip=Array.from({length:M},(_,x)=>{for(let i=1;i<M;i++)if(f(x*i)===1)return i;return 0});
let count=0;
const ok=(a,b)=>{assert.equal(a,b);count++};
const Z=n=>Array.from({length:n},()=>Array(n).fill(0));
const I=n=>Z(n).map((r,i)=>(r[i]=1,r));
const tr=A=>A.map((r,i)=>r.map((_,j)=>A[j][i]));
const plus=(A,B)=>A.map((r,i)=>r.map((x,j)=>f(x+B[i][j])));
const scl=(A,x)=>A.map(r=>r.map(y=>f(x*y)));
function mul(A,B){const C=Z(A.length);
 for(let i=0;i<A.length;i++)for(let k=0;k<A.length;k++)if(A[i][k])
   for(let j=0;j<A.length;j++)if(B[k][j])C[i][j]=f(C[i][j]+A[i][k]*B[k][j]);
 return C;
}
function inv(A){
 const n=A.length,U=A.map((r,i)=>[...r,...I(n)[i]]);
 for(let k=0;k<n;k++){
  const j=U.findIndex((r,i)=>i>=k&&r[k]);
  if(j<0)return null;
  [U[k],U[j]]=[U[j],U[k]];
  const c=ip[U[k][k]];for(let h=k;h<2*n;h++)U[k][h]=f(c*U[k][h]);
  for(let i=0;i<n;i++)if(i!==k){const d=U[i][k];for(let h=k;h<2*n;h++)U[i][h]=f(U[i][h]-d*U[k][h]);}
 }return U.map(r=>r.slice(n));
}
const blk=(A,B,C,D)=>[...A.map((r,i)=>r.concat(B[i])),...C.map((r,i)=>r.concat(D[i]))];
const same=(A,B)=>A.forEach((r,i)=>r.forEach((x,j)=>ok(x,B[i][j])));
const N=40,x=20,R=16;
const id=I(N),z=Z(N),jimag=Array.from({length:M},(_,k)=>k).find(k=>f(k*k)===M-1);
function make(seed,out,rr){
 const T=Z(N);for(let i=0;i<N;i++){const q=(i+1)%N;
  T[q][i]=f(1+4*i*i+seed*((i+x)%3)+((Math.abs(i-x)>R&&Math.abs(q-x)>R)?out:0));}
 const b=plus(scl(id,19+seed),scl(plus(T,tr(T)),-1));
 const P=plus(T,scl(tr(T),-1)),L=blk(id,z,P,id),Ln=blk(id,z,scl(P,-1),id);
 const Q=mul(Ln,blk(id,z,z,tr(b))),F=mul(tr(L),blk(b,z,z,id));
 const s=f(jimag*rr), K=plus(F,scl(Q,-(1+s))), Kstar=tr(plus(F,scl(Q,-(1-s))));
 const bInv=inv(b);
 if(bInv){
  const S=mul(mul(tr(L),blk(b,z,z,tr(bInv))),L),B=plus(S,scl(I(2*N),-(1+s)));
  same(mul(B,Q),K);
  const Ri=inv(B),Ki=inv(K);if(Ri&&Ki){same(Ri,mul(Q,Ki));same(mul(Ri,Ri),mul(mul(Q,Ki),mul(Q,Ki)));}
 }
 return [Q,K,Kstar];
}
function polys([Q,K,Kstar]){
 const H=mul(Kstar,K);
 const E=mul(Q,Kstar), F=mul(mul(Q,plus(I(2*N),scl(H,7))),Kstar);
 return [E,F,mul(E,E),mul(F,F)];
}
for(let seed=1;seed<=12;seed++){
 const A=polys(make(seed,0,seed+1)),B=polys(make(seed,173,seed+1));
 const [Q,K,H]=make(seed,173,seed+1);let nz=0;
 Q.forEach((r,i)=>r.forEach((v,j)=>{const a=i%N,b=j%N,d=Math.abs(a-b);if(Math.min(d,N-d)>2){ok(v,0);ok(K[i][j],0);ok(H[i][j],0);} else if(A[1][i][j]!==B[1][i][j])nz++;}));
 assert.ok(nz>0);
 for(let k=0;k<A.length;k++)for(let j=0;j<2*N;j++){ok(A[k][j][x],B[k][j][x]);ok(A[k][j][x+N],B[k][j][x+N]);}
}
console.log(count+" exact modular sparse-path and inverse checks");
