// Exact replay of ordered right-input comparisons; no stochastic inference is made in the finite field.
const p=1009, mod=x=>((x%p)+p)%p;
const n=4, M=(f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>mod(f(i,j))));
const mul=(A,B)=>M((i,j)=>A[i].reduce((s,x,k)=>s+x*B[k][j],0));
const add=(A,B,t=1)=>M((i,j)=>A[i][j]+t*B[i][j]);
const scale=(A,c)=>M((i,j)=>A[i][j]*c);
const tr=A=>M((i,j)=>A[j][i]);
const I=M((i,j)=>i===j?1:0), O=scale(I,0), Gamma=M((i,j)=>i===j?(i%2?1:-1):0);
const iv=x=>{if(!mod(x))throw Error("bad inverse");let a=mod(x),z=1;for(let i=p-2;i;i>>=1,a=mod(a*a))if(i&1)z=mod(z*a);return z;};
const powers=(A,l)=>{let q=[I];for(let k=1;k<=l;k++)q.push(mul(q.at(-1),A));return q;};
const polys=(A,l,t)=>{let b=[I,t===1?A:scale(A,2)];for(let k=2;k<=l;k++)b.push(add(scale(mul(A,b[k-1]),2),b[k-2],-1));return b;};
let seed=17,kcheck=0;const rand=()=>seed=mod(17*seed+214);
const eq=(A,B)=>{for(let i=0;i<n;i++)for(let j=0;j<n;j++){if(mod(A[i][j]-B[i][j]))throw Error(kcheck);kcheck++;}};
for(let trial=0;trial<39;trial++){
 const H=M(rand), HF=M(rand), dH=add(H,HF,-1), X=add(I,mul(H,H),-1), XF=add(I,mul(HF,HF),-1);
 const dX=scale(add(mul(H,dH),mul(dH,HF)),-1);eq(add(X,XF,-1),dX);
 const XP=powers(X,9), XFP=powers(XF,9);let P=I,PF=I,Pdiff=O,ck=1;
 for(let j=1;j<=9;j++){
  let ts=O;for(let a=0;a<j;a++)ts=add(ts,mul(mul(XP[a],dX),XFP[j-1-a]));
  eq(add(XP[j],XFP[j],-1),ts);
  ck=mod(ck*(2*j-1)*iv(2*j)); P=add(P,XP[j],ck); PF=add(PF,XFP[j],ck);Pdiff=add(Pdiff,ts,ck);
 }
 const D=add(I,mul(Gamma,mul(H,P))), DF=add(I,mul(Gamma,mul(HF,PF)));
 const DD=mul(Gamma,add(mul(H,Pdiff),mul(dH,PF)));eq(add(D,DF,-1),DD);
 const S=mul(tr(D),D), SF=mul(tr(DF),DF), SD=add(mul(tr(D),DD),mul(tr(DD),DF));eq(add(S,SF,-1),SD);
 const Y=add(I,S,-2), YF=add(I,SF,-2), delta=scale(SD,-2);
 const TY=polys(Y,9,1), TF=polys(YF,9,1), U=polys(Y,9,2);let A=I,B=I,dd=O;
 for(let j=1;j<=9;j++){
  let ts=mul(U[j-1],delta);
  for(let k=1;k<j;k++)ts=add(ts,mul(mul(U[j-1-k],delta),TF[k]),2);
  eq(add(TY[j],TF[j],-1),ts);
  const c=mod(2*(10-j)*iv(10));
  A=add(A,TY[j],c);B=add(B,TF[j],c);dd=add(dd,ts,c);
 }
 const [aa,bb]=[powers(A,3),powers(B,3)];
 let c=O;for(let j=0;j<3;j++)c=add(c,mul(mul(aa[j],dd),bb[2-j]));
 eq(add(aa[3],bb[3],-1),c);
}
console.log(kcheck+" exact ordered noncommutative right-vector assertions");
