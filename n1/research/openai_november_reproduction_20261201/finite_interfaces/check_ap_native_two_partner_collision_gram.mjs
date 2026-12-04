import assert from "node:assert/strict";
const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const c=g(a,b);return [a/c,b/c];};
const A=([a,b],[c,d])=>q(a*d+b*c,b*d), S=([a,b],[c,d])=>q(a*d-b*c,b*d), M=([a,b],[c,d])=>q(a*c,b*d), D=([a,b],[c,d])=>q(a*d,b*c);
const pow=([a,b],r)=>r<0?q(b**BigInt(-r),a**BigInt(-r)):q(a**BigInt(r),b**BigInt(r));
const sum=x=>x.reduce(A,q(0)), le=([a,b],[c,d])=>a*d<=b*c;
const ix=[0,1,2], mat=f=>ix.map(i=>ix.map(j=>f(i,j))), dot=(x,y)=>sum(x.map((v,i)=>M(v,y[i])));
const mm=(x,y)=>mat((i,j)=>sum(ix.map(k=>M(x[i][k],y[k][j]))));
const scale=(x,y)=>mat((i,j)=>M(x[i][j],y));
const add=(x,y)=>mat((i,j)=>A(x[i][j],y[i][j]));
const sub=(x,y)=>mat((i,j)=>S(x[i][j],y[i][j]));
const L=(x,y)=>dot(x.flat(),y.flat());
let count=0;const eq=(x,y)=>{assert.deepStrictEqual(x,y);count++;};const ok=x=>{assert(x);count++;};
for(let b=2;b<=6;b++)for(let j=1;j<b;j++)for(let s=1;s<=4;s++)for(let d=1;d<=4;d++){
 const r=q(j,b), E=[0,1,3], N=2*(s+d+3), z=sum(E.map(e=>pow(r,N*e))), sigma=1; 
 const W=mat((i,k)=>q((i+k)%2===1?(i+k+1):0));
 const B=t=>mat((i,k)=>M(W[i][k],pow(r,t*(E[k]-E[i]))));
 const X=mm(B(s+d),B(s));
 const U=mat((i,k)=>M(pow(r,N/2*E[i]),X[i][k]));
 const V=mat((i,k)=>sum(ix.map(l=>M(M(W[i][l],W[l][k]),pow(r,(N/2-s-d)*E[i]+d*E[l]+s*E[k])))));
 eq(U,V);
 eq(D(L(U,U),z),D(sum(ix.map(i=>M(pow(r,N*E[i]),dot(X[i],X[i])))),z));
 const Y=mat((i,k)=>D(U[i][k],pow(r,sigma*(E[i]+E[k]))));
 for(let cut=0;cut<=3;cut++){
  const P=mat((i,k)=>E[i]<=cut&&E[k]<=cut?U[i][k]:q(0));
  ok(le(q(0),S(L(U,U),L(P,P))));
  ok(le(S(L(U,U),L(P,P)),M(pow(r,2*sigma*cut),L(Y,Y))));
 }
 const C0=mat((i,k)=>q(i===k?1:0)), C1=mat((i,k)=>q(i===0&&k===0?1:0));
 const a=L(C0,C0),c=L(C0,C1),e=L(C1,C1), x=L(U,C0),y=L(U,C1), delta=S(M(a,e),M(c,c));
 const u=D(S(M(e,x),M(c,y)),delta),v=D(S(M(a,y),M(c,x)),delta);
 const R=sub(U,add(scale(C0,u),scale(C1,v)));
 eq(L(R,C0),q(0));eq(L(R,C1),q(0));eq(L(R,R),S(L(U,U),A(M(u,x),M(v,y))));
}
const raw=mat((i,k)=>q(i===2&&k===2?1:0));
eq(raw[0][0],q(0));eq(L(raw,raw),q(1));
console.log(count+" exact two-partner endpoint Gram checks");
