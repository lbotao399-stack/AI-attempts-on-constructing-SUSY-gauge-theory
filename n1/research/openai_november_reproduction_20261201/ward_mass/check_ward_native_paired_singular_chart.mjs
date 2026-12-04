import assert from 'node:assert/strict';
let count=0;
const ck=x=>{assert(x);++count};
const mat=(n,m,f=()=>0n)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
const tr=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]);
const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((s,v,k)=>s+v*B[k][j],0n));
const add=(A,B,s=1n)=>mat(A.length,A[0].length,(i,j)=>A[i][j]+s*B[i][j]);
const eq=(A,B)=>A.every((r,i)=>r.every((v,j)=>v===B[i][j]));
const pf=A=>{
 if(!A.length)return 1n;
 let out=0n;for(let j=1;j<A.length;j++)if(A[0][j])out+=BigInt(j%2?1:-1)*A[0][j]*pf(A.filter((_,i)=>i!==0&&i!==j).map(r=>r.filter((_,i)=>i!==0&&i!==j)));return out;
};
let state=4786339;const rnd=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return BigInt((state>>>18)%9-4)};
const A=[[0n,1n],[-1n,0n]],Ai=[[0n,-1n],[1n,0n]];
for(let n=0;n<144;n++){
 const C=n%4===0?mat(2,2):mat(2,2,rnd);
 const d=n%4===0?0n:rnd(),D=[[0n,d],[-d,0n]];
 const U=mat(4,2,rnd),Ug=U.slice(0,2),Ub=U.slice(2);
 const Z=mat(4,2,rnd),Zg=Z.slice(0,2),Zb=Z.slice(2);
 const b=n%3===0?0n:rnd(),B=[[0n,b],[-b,0n]],k=rnd(),K=[[0n,k],[-k,0n]];
 const M=mat(4,4,(i,j)=>i<2?(j<2?A[i][j]:C[i][j-2]):(j<2?-C[j][i-2]:D[i-2][j-2]));
 const Mp=add(M,mul(mul(U,B),tr(U)));
 const F=mat(6,6,(i,j)=>i<4?(j<4?Mp[i][j]:Z[i][j-4]):(j<4?-Z[j][i-4]:K[i-4][j-4]));
 const J=A.map((r,i)=>[...C[i],...Zg[i],0n,0n,...Ug[i]]);
 const L=mat(8,8);
 for(const [at,block] of [[0,D],[2,K],[4,B]])for(let i=0;i<2;i++)for(let j=0;j<2;j++)L[at+i][at+j]=block[i][j];
 for(const [ix,jx,block] of [[0,2,Zb],[0,6,Ub],[4,6,[[1n,0n],[0n,1n]]]])for(let i=0;i<2;i++)for(let j=0;j<2;j++){
  L[ix+i][jx+j]=block[i][j];L[jx+j][ix+i]=-block[i][j];
 }
 const Q=mul(mul(tr(J),Ai),J),S=add(L,Q);
 ck(pf(F)===-pf(S));
 if(n%4===0)ck(pf(M)===0n);
 const perm=[1,0,2,3,4,5], swapped=mat(6,6,(i,j)=>F[perm[i]][perm[j]]);
 ck(pf(swapped)===pf(S));
 const X=mat(2,8,rnd),R=add(J,mul(A,X),-1n),Q0=add(mul(tr(J),X),mul(tr(X),R),-1n);
 ck(eq(Q,add(Q0,mul(mul(tr(R),Ai),R))));ck(eq(Q0,add(mat(8,8),tr(Q0),-1n)));
 const weights=Array.from({length:8},(_,i)=>BigInt(1+(i+n)%4));
 ck(pf(mat(8,8,(i,j)=>weights[i]*S[i][j]*weights[j]))===pf(S)*weights.reduce((a,b)=>a*b,1n));
}
for(let i=0;i<160;i++){
 const a=[i%4,(i*7)%11,(i*9)%13].map(BigInt);
 const Eraw=mat(6,6,rnd),E=add(Eraw,tr(Eraw),-1n);
 const Q=mat(6,6,(j,k)=>j%2===0&&k===j+1?a[j/2]:k%2===0&&j===k+1?-a[k/2]:0n);
 const f=t=>pf(add(Q,E,t));
 const expected=a.reduce((s,_,k)=>s+E[2*k][2*k+1]*a.filter((_,j)=>j!==k).reduce((x,y)=>x*y,1n),0n);
 ck(12n*expected===8n*(f(1n)-f(-1n))-(f(2n)-f(-2n)));
}
console.log(count+' exact retained-mode, oriented-source, quadratic and Pf derivative checks');
