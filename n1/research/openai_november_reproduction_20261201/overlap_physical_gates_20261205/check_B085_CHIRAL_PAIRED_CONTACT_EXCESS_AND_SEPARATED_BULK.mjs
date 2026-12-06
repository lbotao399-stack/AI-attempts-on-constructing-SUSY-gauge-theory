import assert from "node:assert/strict";
const p=1009,v=x=>(x%p+p)%p,rec=x=>{let o=1; for(let a=v(x),k=p-2;k;k>>=1,a=v(a*a))if(k&1)o=v(o*a);if(!v(x))throw Error("zero");return o;};
const mm=(a,b)=>mat(a.length,b[0].length,(i,j)=>a[i].reduce((x,y,k)=>x+y*b[k][j],0)), mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>v(f(i,j))));
const tr=a=>mat(a[0].length,a.length,(i,j)=>a[j][i]), eye=n=>mat(n,n,(i,j)=>i===j?1:0);
const add=(a,b,k=1)=>mat(a.length,a[0].length,(i,j)=>a[i][j]+k*b[i][j]);
const iseq=(a,b)=>a.every((r,i)=>r.every((x,j)=>x===b[i][j]));
const pair=(a,b)=>{const n=a.length,m=b.length;return mat(n+m,n+m,(i,j)=>i<n&&j<n?a[i][j]:i>=n&&j>=n?b[i-n][j-n]:0);};
const mix=(a,b,c,d)=>mat(a.length+d.length,a.length+d.length,(i,j)=>i<a.length?(j<a.length?a[i][j]:b[i][j-a.length]):(j<a.length?c[i-a.length][j]:d[i-a.length][j-a.length]));
const elim=Z=>{
 const n=Z.length,A=Z.map((r,i)=>r.concat(eye(n)[i]));let det=1;
 for(let i=0;i<n;i++){
  const j=A.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return {det:0};
  if(j!==i){[A[i],A[j]]=[A[j],A[i]];det=v(-det);}
  const q=A[i][i];det=v(det*q);const z=rec(q);A[i]=A[i].map(x=>v(x*z));
  for(let k=0;k<n;k++)if(k!==i){const t=A[k][i];A[k]=A[k].map((x,l)=>v(x-t*A[i][l]));}
 }return {det,inv:A.map(r=>r.slice(n))};
};
const pf=a=>{
 if(!a.length)return 1;
 let x=0;
 for(let j=1;j<a.length;j++)if(a[0][j]){
  const b=a.filter((_,i)=>i!==0&&i!==j).map(r=>r.filter((_,k)=>k!==0&&k!==j));
  x=v(x+(j%2?1:-1)*a[0][j]*pf(b));
 }
 return x;
};
const mp=(n,x)=>mat(n,n,(i,j)=>i===j?x[i]:0);
const J=[[0,1],[p-1,0]], C4=pair(J,J), C=pair(C4,C4), I=eye(4);
const eq=(a,b)=>{assert(iseq(a,b));checks++;};
let checks=0, cases=0;
for(let a=1;a<=30;a++)for(let b=1;b<=23;b++){
 const R=(x,y,z)=>mat(4,4,(i,j)=>i===j?x+Math.floor(i/2)*y:Math.abs(i-j)===2?z:0);
 const X=mat(4,4,(i,j)=>{
  const A=a+i/2|0,B=b+2*(j/2|0);
  return (i%2)===(j%2)?(i%2?-1:1)*(A+B):A*B;
 });
 const M=mat(4,4,(i,j)=>-X[j][i]),S=mix(R(a+1,b,b-a),X,M,R(b+2,a,a+b));
 eq(mm(tr(S),C),mm(C,S));
 const A=elim(S).inv;if(!A)continue;
 const d=mp(4,[1,1,a,a]),e=mp(4,[b,b,2,2]),zp=mp(4,[0,0,0,0]),
       U=mm(d,d),V=mm(e,e),AU=add(A,pair(U,zp)),AV=add(A,pair(zp,V)),AB=add(A,pair(U,V));
 const q0=pf(mm(C,A)), q1=pf(mm(C,AU)),q2=pf(mm(C,AV)),q3=pf(mm(C,AB));
 const B1=add(I,mm(mm(d,R(a+1,b,b-a)),d)), B2=add(I,mm(mm(e,R(b+2,a,a+b)),e)), W=mm(mm(d,X),e);
 const h1=elim(B1),h2=elim(B2);if(!q0||!h1.inv||!h2.inv)continue;
 assert.equal(v(q1*q1),v(q0*q0*h1.det));checks++;
 assert.equal(v(q2*q2),v(q0*q0*h2.det));checks++;
 const block=add(B2,mm(mm(tr(W),h1.inv),W)), dblock=elim(block).det;
 assert.equal(v(q3*q3),v(q0*q0*h1.det*dblock));checks++;
 const P=add(I,mm(mm(mm(h2.inv,tr(W)),h1.inv),W));
 assert.equal(v(q3*q3*q0*q0),v(q1*q1*q2*q2*elim(P).det));checks++;
 eq(mm(C4,W),mat(4,4,(i,j)=>-mm(W,C4)[i][j]));
 cases++;
}
for(let a=1;a<=23;a++)for(let b=1;b<=12;b++){
 const u=[[a],[b]], H=mp(2,[a+1,b+2]), R=mm(u,tr(u)), i=eye(2), d=v(a*a+b*b);if(!d)continue;
 const E=add(i,R,-rec(d)), B=add(add(i,H),R);
 eq(mm(E,E),E);
 eq(mm(mm(E,B),E),mm(mm(E,add(i,H)),E));
 eq(mm(E,R),mat(2,2,()=>0));
}
const M8=mat(8,8,()=>0);
assert.equal(pf(mm(C,M8)),0);
console.log(cases+" crossed-block fixtures, "+checks+" exact determinant and charge assertions");
