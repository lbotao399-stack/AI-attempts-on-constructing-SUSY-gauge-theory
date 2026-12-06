const W=1009, M=x=>((x%W)+W)%W;
function inv(x){if(!M(x))throw Error('zero');let r=1,e=W-2;while(e){if(e&1)r=M(r*x);e>>=1;x=M(x*x);}return r;}
const n=8,I=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const z=()=>I.map(r=>r.map(()=>0)), sc=(A,t)=>A.map(r=>r.map(v=>M(t*v)));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>M(v+B[i][j])));
const mat=(A,B)=>A.map(r=>B[0].map((_,j)=>M(r.reduce((v,x,k)=>v+x*B[k][j],0))));
function reduce(A, inverse=false){
 const B=A.map((r,i)=>inverse?[...r,...I[i]]:r.slice());
 let d=1;
 for(let j=0;j<n;j++){
   let u=B.findIndex((r,i)=>i>=j&&r[j]);if(u<0)return inverse?null:0;
   if(u!==j){[B[u],B[j]]=[B[j],B[u]];d=M(-d);}
   d=M(d*B[j][j]);B[j]=B[j].map(x=>M(x*inv(B[j][j])));
   for(let i=0;i<n;i++)if(i!==j){const t=B[i][j];B[i]=B[i].map((v,k)=>M(v-t*B[j][k]));}
 }
 return inverse?B.map(r=>r.slice(n)):d;
}
function gw(D,i,t){
 const a=M(t*t*inv(1+t*t)),b=M(t*inv(1+t*t));
 for(let j=0;j<4;j++)D[i+j][i+j]=a;
 for(let j=0;j<2;j++){D[i+j][i+j+2]=M((-1)**j*b);D[i+j+2][i+j]=M(-((-1)**j)*b);}
}
function pair(P,i,j,t){
 const den=inv(1+t*t);
 for(let a=0;a<2;a++){P[i+a][i+a]=den;P[j+a][j+a]=M(t*t*den);P[i+a][j+a]=P[j+a][i+a]=M(t*den);}
}
let tests=0;
for(let s=0;s<8;s++)for(let t=1;t<9;t++)for(let q=0;q<10;q++)for(let u=1;u<6;u++)for(let shape=0;shape<4;shape++){
 const D=z(),P=shape===3?I:z();
 if(s===0){D[2][2]=D[3][3]=1;}else gw(D,0,s);
 gw(D,4,t);
 let r=shape===3?n:2*shape;
 if(shape===1||shape===2)pair(P,0,4,q);
 if(shape===2)pair(P,2,6,q+1);
 const Q=add(I,sc(P,-1)),a=M(u*inv(1+u));
 const DA=add(sc(D,1-a),sc(I,a)), DAi=reduce(DA,true);
 if(!DAi)continue; // exceptional modular reductions are not used
 const inner=add(P,mat(Q,mat(D,mat(DAi,Q))));
 const L=reduce(add(D,sc(P,u))); let f=1;for(let j=0;j<r;j++)f=M(f*(1+u));
 const R=M(f*reduce(DA)*reduce(inner));
 if(L!==R)throw Error([s,t,q,u,shape,L,R]);tests++;
}
let convex=0;
for(let a=0n;a<=30n;a++)for(let b=0n;b<=30n;b++)for(let k=1n;k<=7n;k++){
 if((a*a+b*b)**k > 2n**(k-1n)*(a**(2n*k)+b**(2n*k)))throw Error('sharp norm');
 convex++;
}
console.log({determinants:tests,norms:convex});
