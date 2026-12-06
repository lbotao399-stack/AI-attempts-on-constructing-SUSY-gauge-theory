const p=1009, mod=x=>((x%p)+p)%p;
function inv(x){x=mod(x);if(!x)throw Error('zero');let r=1,e=p-2;while(e){if(e&1)r=mod(r*x);x=mod(x*x);e>>=1;}return r;}
const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const z=n=>id(n).map(r=>r.map(()=>0));
const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>mod(v+B[i][j])));
const sc=(A,t)=>A.map(r=>r.map(v=>mod(t*v)));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((v,a,k)=>v+a*B[k][j],0))));
function red(A,iv=false){
 const n=A.length,I=id(n),Z=A.map((r,i)=>iv?[...r,...I[i]]:r.slice());let d=1;
 for(let j=0;j<n;j++){
  let h=Z.findIndex((r,i)=>i>=j&&r[j]);if(h<0)return iv?null:0;
  if(h!==j){[Z[h],Z[j]]=[Z[j],Z[h]];d=mod(-d);}
  const u=inv(Z[j][j]);d=mod(d*Z[j][j]);Z[j]=Z[j].map(e=>mod(e*u));
  for(let i=0;i<n;i++)if(i!==j){const r=Z[i][j];Z[i]=Z[i].map((v,k)=>mod(v-r*Z[j][k]));}
 }
 return iv?Z.map(r=>r.slice(n)):d;
}
function gw(D,i,t){
 const a=mod(t*t*inv(1+t*t)),b=mod(t*inv(1+t*t));
 for(let j=0;j<4;j++)D[i+j][i+j]=a;
 for(let j=0;j<2;j++){D[i+j][i+j+2]=mod((-1)**j*b);D[i+j+2][i+j]=mod(-((-1)**j)*b);}
}
const W=[0,1,4,5], V=[2,3,6,7], Y=[...W,...V], slice=(A,x,y)=>x.map(i=>y.map(j=>A[i][j]));
const diag=xs=>id(xs.length).map((r,i)=>r.map(v=>mod(v*xs[i])));
let count=0;
for(let s=0;s<7;s++)for(let t=1;t<=7;t++)for(let u=1;u<=7;u++){
 let D=z(8);gw(D,0,s);gw(D,4,t);
 const Dm=add(sc(D,1-u),sc(id(8),u)), Di=red(Dm,true);if(!Di)continue;
 const K=add(Di,sc(id(8),-1)),K0=slice(K,Y,Y),X=slice(K,W,W),Ym=slice(K,V,V),M=slice(K,W,V),Mt=slice(K,V,W);
 for(let e=1;e<7;e++){
  const B=diag([e,e,e+3,e+3]), N=add(id(4),mul(Ym,B)), Ni=red(N,true);if(!Ni)continue;
  const H=add(X,sc(mul(M,mul(B,mul(Ni,Mt))),-1));
  const R=diag([0,0,e+7,e+7]),J=add(id(4),mul(H,R)),Ji=red(J,true);if(!Ji)continue;
  for(let a=0;a<7;a++){
   const A=diag([a,a,e+7,e+7]);const all=diag([a,a,e+7,e+7,e,e,e+3,e+3]);
   const lhs=red(add(id(8),mul(K0,all))),rhs=mod(red(N)*red(add(id(4),mul(H,A))));
   if(lhs!==rhs)throw Error('Schur');count++;
   const split=mod(red(J)*red(add(id(4),mul(Ji,mul(H,diag([a,a,0,0]))))));
   if(red(add(id(4),mul(H,A)))!==split)throw Error('subset split');count++;
  }
 }
}
console.log(count);
