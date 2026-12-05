// Integer replay of Wilson m0=1 identities in fluctuating adjoint-link slices.
const n=36,d=18,Z=(m=n)=>Array.from({length:m},()=>Array(m).fill(0));
const Id=Z();for(let i=0;i<n;i++)Id[i][i]=1;
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
function mul(A,B){const C=Z(A.length);for(let i=0;i<A.length;i++)for(let k=0;k<A.length;k++)if(A[i][k])for(let j=0;j<A.length;j++)C[i][j]+=A[i][k]*B[k][j];return C}
const plus=(A,B,t=1)=>A.map((r,i)=>r.map((x,j)=>x+t*B[i][j]));
const scale=(A,t)=>A.map(r=>r.map(x=>x*t));
const comm=(A,B)=>plus(mul(A,B),mul(B,A),-1);
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
function shift(axis,r){const T=Z(d);for(let y=0;y<3;y++)for(let x=0;x<2;x++){
const src=(y*2+x)*3, dst=axis?(((y+1)%3)*2+x)*3:(y*2+(x+1)%2)*3;
const q=r()%3, signs1=r()%2?1:-1,signs2=r()%2?1:-1;
const ap=axis&&y===2?-1:1;
[signs1,signs2,signs1*signs2].forEach((v,j)=>T[dst+(j+q)%3][src+j]=v*ap);
}return T}
function lift(T,G){const X=Z();for(let l=0;l<2;l++)for(let k=0;k<2;k++)for(let i=0;i<d;i++)for(let j=0;j<d;j++)X[l*d+i][k*d+j]=G[l][k]*T[i][j];return X}
const sid=[[1,0],[0,1]],g0=[[0,1],[1,0]],g1=[[1,0],[0,-1]];let seed=9,c=0;
const r=()=>{seed=48271*seed%2147483647;return seed};
const ok=b=>{if(!b)throw Error("actual link identity");c++};
for(let it=0;it<100;it++){
 const S=shift(0,r),T=shift(1,r);
 const X=lift(S,sid),Y=lift(T,sid);
 const B0=plus(plus(scale(Id,2),X,-1),tr(X),-1),B1=plus(plus(scale(Id,2),Y,-1),tr(Y),-1); // 2Wμ
 const K0=lift(plus(S,tr(S),-1),g0),K1=lift(plus(T,tr(T),-1),g1); // 2Kμ
 const W=plus(B0,B1),K=plus(K0,K1),Q=plus(W,Id,-2),A=plus(Q,K); // 2A
 ok(eq(mul(tr(plus(X,Id,-1)),plus(X,Id,-1)),B0));
 ok(eq(scale(mul(K0,K0),-1),plus(scale(B0,4),mul(B0,B0),-1)));
 ok(eq(scale(mul(K1,K1),-1),plus(scale(B1,4),mul(B1,B1),-1)));
 const antiB=plus(mul(B0,B1),mul(B1,B0)),antiK=plus(mul(K0,K1),mul(K1,K0));
 ok(eq(mul(tr(A),A),plus(plus(plus(scale(Id,4),antiB),comm(W,K)),antiK,-1)));
 const Xd=plus(X,Id,-1);
 ok(eq(plus(mul(B0,B1),mul(tr(Xd),mul(B1,Xd)),-1),mul(tr(Xd),comm(Xd,B1))));
}
console.log(c+" exact integer checks");
