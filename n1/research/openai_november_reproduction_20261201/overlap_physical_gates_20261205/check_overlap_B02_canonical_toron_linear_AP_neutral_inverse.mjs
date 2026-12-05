const Z=n=>Array.from({length:n},()=>Array(n).fill(0n));
const Id=n=>Z(n).map((r,i)=>r.map((_,j)=>i===j?1n:0n));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>{let C=Z(A.length);for(let i=0;i<A.length;i++)for(let k=0;k<A.length;k++)if(A[i][k])for(let j=0;j<A.length;j++)C[i][j]+=A[i][k]*B[k][j];return C;};
const add=(A,B,c=1n)=>A.map((r,i)=>r.map((x,j)=>x+c*B[i][j]));
let n=0;
for(let T=4;T<=42;T+=2){
const m=T/2,S=Z(T);for(let t=0;t<T;t++)S[t][(t+1)%T]=t<T-1?1n:-1n;
for(const gamma of [-1n,1n]){
 const A=gamma===-1n?S:tr(S),H=add(Id(T),A,-1n);let P=Id(T),Q=Z(T);
 for(let r=0;r<T;r++){Q=add(Q,P);P=mul(P,A);}
 const W=mul(H,Q);
 for(let i=0;i<T;i++)for(let j=0;j<T;j++){if(W[i][j]!==(i===j?2n:0n))throw Error('AP inverse');n++;}
 // In coordinate order [1-m,...,0,1,...,m], Θt=1−t has row index T−1−column index.
 for(let s=m;s<T;s++)for(let t=m;t<T;t++){
 const g=gamma*Q[s][T-1-t];if(g!==1n)throw Error('physical native folded inverse');n++;}
}}
console.log(n);
