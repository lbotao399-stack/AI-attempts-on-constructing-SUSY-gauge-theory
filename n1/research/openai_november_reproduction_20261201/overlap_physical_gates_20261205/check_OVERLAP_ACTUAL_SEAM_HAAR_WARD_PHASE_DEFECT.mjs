const P=1009,md=x=>((x%P)+P)%P; let n=0;const ck=x=>{if(!x)throw Error('check '+n);n++};
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>md(r.reduce((s,x,k)=>s+x*B[k][j],0))));
const s=(A,B)=>A.map((r,i)=>r.map((x,j)=>md(x-B[i][j])));
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>md(x+B[i][j])));
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const K=(a,b)=>[[1,a],[b,md(1+a*b)]];
const I=(A)=>[[A[1][1],md(-A[0][1])],[md(-A[1][0]),A[0][0]]];
const pf=A=>A[0][1]*A[2][3]-A[0][2]*A[1][3]+A[0][3]*A[1][2];
for(let i=1;i<=1500;i++){
 const A=K(i%P,(3*i+7)%P), B=K((11*i)%P,(5*i+9)%P), C=K((9*i)%P,(4*i+3)%P), D=K((2*i)%P,(7*i+5)%P), T=[[i,i+1],[i-1,-i]],V=[[2*i,3*i+1],[i-1,-2*i]];
 const Q=M(M(M(A,B),C),D), xd=s(M(T,Q),M(M(M(M(A,B),C),V),D));
 ck(eq(xd,add(s(M(T,Q),M(Q,T)),M(Q,s(T,M(M(I(D),V),D))))));
 const F=Array.from({length:4},(_,u)=>Array.from({length:4},(_,v)=>u<v?md(i*(u+v+3)+11*u*v):u===v?0:md(-(i*(u+v+3)+11*u*v))));
 const l=[i%P,3,i%7,11],r=[i%31,7,3*i%P,5];
 const S=l.map((v,j)=>l.map((u,k)=>md(r[j]*u-v*r[k])));
 const d=md(pf(add(F,S))-pf(F)-pf(S));
 const [a,b,c,d0,e,f]=[F[0][1],F[0][2],F[0][3],F[1][2],F[1][3],F[2][3]];
 const cof=[[0,-f,e,-d0],[f,0,-c,b],[-e,c,0,-a],[d0,-b,a,0]];
 const raw=md(l.reduce((z,x,j)=>z+x*cof[j].reduce((t,y,k)=>t+y*r[k],0),0));
 ck(d===raw);
}
if(typeof console!=="undefined")console.log(n+" exact identities");n