// BigInt replays of the rectangular Gram inequality and exact quaternionic source coefficient.
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
const T=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const M=(A,B)=>A.map(r=>T(B).map(q=>r.reduce((s,x,i)=>s+x*q[i],0n)));
const det=A=>{let val=0n;const n=A.length;
 const rec=(i,u,p,sign)=>{if(i===n){val+=sign*p;return;}
 for(let j=0;j<n;j++)if(!(u&(1<<j))){
   let rhs=u>>(j+1),sg=1n;while(rhs){sg=-sg;rhs&=rhs-1;}
   rec(i+1,u|(1<<j),p*A[i][j],sign*sg);
 }}
 rec(0,0,1n,1n);return val;};
const tr=A=>A.reduce((s,r,i)=>s+r[i],0n);
let rng=31n,n=0;
const R=()=>{rng=(1664525n*rng+1013904223n)&4294967295n;return (rng%17n)-8n;};
const mk=n=>Array.from({length:n},()=>Array.from({length:n},R));
const eq=(a,b)=>{if(a!==b)throw Error('exact equality');++n;};
const le=(a,b)=>{if(a>b)throw Error('exact inequality');++n;};
for(let i=0;i<4096;i++){
 let C=mk(3),K=mk(3), S=mk(3);
 const X=add(M(T(C),C),S.map((r,a)=>r.map((x,b)=>x-S[b][a])));
 const L=det(add(I(3),M(K,X))), Q=det(add(I(3),M(K,T(K))));
 const W=det(add(I(3),M(T(X),X))), D=det(add(I(3),X));
 le(L*L,Q*W);le(W,D*D);
 const H=M(T(C),C), allPairs=[ [0,1],[0,2],[1,2] ].reduce((z,[j,k])=>z+H[j][j]*H[k][k]-H[j][k]*H[k][j],0n);
 const tt=2n*tr(H),tt2=2n*tr(M(H,H));
 eq(tt*tt-2n*tt2,8n*allPairs);
}
console.log(n+" exact BigInt Gram and quaternionic four-row coefficient checks");