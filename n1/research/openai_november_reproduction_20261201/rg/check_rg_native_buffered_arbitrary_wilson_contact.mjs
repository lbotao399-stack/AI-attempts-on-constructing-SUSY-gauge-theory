import assert from 'node:assert/strict';
const P=1009,mod=x=>(x%P+P)%P;
const pow=(x,n)=>{let r=1;for(;n;n>>=1,x=mod(x*x))if(n&1)r=mod(r*x);return r;};
const eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1:0));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((a,v,k)=>mod(a+v*B[k][j]),0)));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>mod(v+B[i][j])));
const sub=(A,B)=>A.map((r,i)=>r.map((v,j)=>mod(v-B[i][j])));
const scale=(A,c)=>A.map(r=>r.map(v=>mod(c*v)));
function inv(A){const n=A.length,B=A.map((r,i)=>[...r,...eye(n)[i]]);
 for(let i=0;i<n;i++){const j=B.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;
 [B[i],B[j]]=[B[j],B[i]];const f=pow(B[i][i],P-2);B[i]=B[i].map(v=>mod(f*v));
 for(let j=0;j<n;j++)if(j!==i){const g=B[j][i];B[j]=B[j].map((v,k)=>mod(v-g*B[i][k]));}
 }return B.map(r=>r.slice(n));}
const c=mod(3*pow(5,P-2)),s=mod(4*pow(5,P-2)),ns=mod(-s),a=[[1,0,0],[0,c,ns],[0,s,c]],b=[[c,0,s],[0,1,0],[ns,0,c]],I=eye(3);
let checks=0,cases=0;
for(let n=3;n<=9;n++)for(let move=0;move<n;move++)for(let mask=0;mask<8;mask++){
 const d=3*n, id=eye(d),A=id.map(r=>r.map(()=>0));
 for(let j=0;j<n;j++){
  const U=j===move?a:j===(move+1)%n?b:j===(move+2)%n?mul(a,b):I;
  for(let k=0;k<3;k++)for(let l=0;l<3;l++)A[3*j+k][3*((j+1)%n)+l]=mod(((mask>>(j%3))&1?-1:1)*U[k][l]);
 }
 const IdA=sub(id,A);
 assert.deepEqual(mul(tr(IdA),IdA),sub(sub(scale(id,2),A),tr(A)));checks++;
 const B=add(A,scale(id,3+mask)),G=inv(B);if(!G)continue;
 const inds=[0,1,2,d-3,d-2,d-1],E=id.map(r=>inds.map(i=>r[i])),Et=tr(E),C=inds.map((_,i)=>inds.map((_,j)=>i<3&&j>=3?sub(a,I)[i][j-3]:i>=3&&j<3?tr(sub(a,I))[i-3][j]:0));
 const W=inv(add(eye(inds.length),mul(mul(mul(Et,G),E),C)));if(!W)continue;
 const Update=mul(mul(E,C),Et), Correct=sub(G,mul(mul(mul(mul(mul(G,E),C),W),Et),G));
 assert.deepEqual(mul(add(B,Update),Correct),id);checks++;cases++;
}
console.log({checks,cases,scope:'exact actual adjoint shift energy and finite Wilson-block update algebra'});
