// Independent finite-field C04 source Schur replay, using chi'=sqrt(3) chi.
const p=1009,m=x=>(x%p+p)%p;
const pw=(a,n)=>{let y=1;for(a=m(a);n;n>>=1,a=m(a*a))if(n&1)y=m(y*a);return y;};
const inv=x=>{if(!m(x))throw Error("pivot");return pw(x,p-2);};
const mt=A=>A[0].map((_,i)=>A.map(r=>r[i])),sum=a=>m(a.reduce((s,x)=>s+x,0)), mm=(A,B)=>A.map(r=>mt(B).map(q=>sum(r.map((u,i)=>u*q[i]))));
function inverse(A){const N=A.length,W=A.map((r,i)=>r.concat(A.map((_,j)=>+(i===j))));for(let j=0;j<N;j++){
 let k=W.findIndex((r,i)=>i>=j&&m(r[j]));if(k<0)return null;[W[j],W[k]]=[W[k],W[j]];
 let a=inv(W[j][j]);W[j]=W[j].map(x=>m(a*x));for(let i=0;i<N;i++)if(i!==j){const z=W[i][j];W[i]=W[i].map((x,k)=>m(x-z*W[j][k]));}}
 return W.map(r=>r.slice(N));}
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>m(x+B[i][j])));
const cols=(N,f)=>Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>f(i,j)));
const C=[[0,1],[-1,0]];
const parity=(a,b)=>{let k=0;for(let i=0;i<10;i++)if(a>>i&1)for(let j=0;j<i;j++)k^=(b>>j)&1;return k?-1:1;};
function w(P,Q){const A=Array(P.length).fill(0);for(let i=0;i<P.length;i++)if(P[i])for(let j=0;j<Q.length;j++)if(Q[j]&&!(i&j))A[i|j]=m(A[i|j]+parity(i,j)*P[i]*Q[j]);return A;}
function ex(A){const n=A.length,P=Array(1<<n).fill(0);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)P[1<<i|1<<j]=m(A[i][j]);let E=P.map((_,i)=>+(i===0)),T=E;for(let k=1;k<=n/2;k++){T=w(T,P).map(x=>m(x*inv(k)));E=E.map((x,i)=>m(x+T[i]));}return E;}
let n=0,zero=0;const ck=(b)=>{if(!b)throw Error("C04 independent identity "+n);n++;};
for(let u=0;u<24;u++){
 const alpha=u%3===0?0:1+u, beta=2+u,b=u%3===0?0:u+2;
 const A0=[[0,alpha,b,0],[-alpha,0,0,2*b],[-b,0,0,beta],[0,-2*b,-beta,0]];
 if(!inverse(A0))zero++;
 const A=add(A0,cols(4,(i,j)=>i<2&&j<2?C[i][j]:0)),H=inverse(A);if(!H)continue;
 const J=[[1,0,0,0],[0,1,0,0]];
 const B=mm(C,J).map(r=>r.map(x=>m(-x))).concat(Array.from({length:3},(_,i)=>Array.from({length:4},(_,j)=>(u+2)*(i+1)+(i+2*j)**2)));
 const Cb=cols(5,(i,j)=>i<2&&j<2?C[i][j]:0);
 const full=cols(9,(i,j)=>i<4?(j<4?A[i][j]:-B[j-4][i]):j<4?B[i-4][j]:Cb[i-4][j-4]);
 const S=add(Cb,mm(mm(B,H),mt(B))),D=ex(full),R=ex(S),a=ex(A).at(-1);
 for(let k=0;k<R.length;k++)ck(D[(k<<4)|15]===m(a*R[k]));
 const Ac=S.slice(0,2).map(r=>r.slice(0,2));ck((!inverse(A0))===(!inverse(Ac)));
}
console.log({exactSourceSchurChecks:n,physicalSingularFixtures:zero});

