import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const f=(a,b=1n)=>{a=BigInt(a); b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];};
const z=f(0),u=f(1);
const add=([a,b],[c,d])=>f(a*d+b*c,b*d),neg=([a,b])=>[-a,b];
const sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>f(a*c,b*d), div=(a,b)=>mul(a,f(b[1],b[0]));
const sum=a=>a.reduce(add,z), dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i])));
const abs=x=>x[0]<0n?neg(x):x, sg=x=>x[0]<0n?f(-1):x[0]>0n?u:z;
const tr=A=>A.map((r,i)=>r[i]).reduce(add,z);
const T=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const mm=(a,b)=>{const bt=T(b); return a.map(w=>bt.map(v=>dot(w,v)));};
const mat=(n,F)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>F(i,j)));
const Id=n=>mat(n,(i,j)=>i===j?u:z);
const Am=(a,b)=>a.map((r,i)=>r.map((x,j)=>add(x,b[i][j])));
const inv=A=>{const n=A.length, B=A.map((r,i)=>[...r,...Id(n)[i]]);
 for(let i=0;i<n;i++){
  const j=B.findIndex((r,k)=>k>=i&&r[i][0]!==0n);assert.ok(j>=0);
  [B[i],B[j]]=[B[j],B[i]];
  const x=B[i][i];B[i]=B[i].map(w=>div(w,x));
  for(let k=0;k<n;k++){if(k===i)continue;const y=B[k][i];B[k]=B[k].map((w,j)=>sub(w,mul(y,B[i][j])));}
 }
 return B.map(r=>r.slice(n));
};
const sc=(a,b)=>a.map(r=>r.map(x=>mul(x,b)));
function Gaussian(K,H){
 const n=K.length,c=[u],d=[z];
 for(let m=1;m<1<<n;m++){
  const pos=Array.from({length:n},(_,i)=>i).filter(i=>m&(1<<i));
  if(pos.length%2){c.push(z);d.push(z);continue;}
  const a=pos[0];let x=z,y=z;
  for(let j=1;j<pos.length;j++){
   const b=pos[j],q=m^(1<<a)^(1<<b),s=j%2?u:f(-1);
   x=add(x,mul(s,mul(K[a][b],c[q])));
   y=add(y,mul(s,add(mul(K[a][b],d[q]),mul(H[a][b],c[q]))));
  }
  c.push(x);d.push(y);
 }
 return [c,d];
}
let checks=0;
const eq=(a,b)=>{assert.equal(sub(a,b)[0],0n);checks++};
const le=(a,b)=>{assert.ok(sub(b,a)[0]>=0n);checks++};
const counter=[];
for(let run=0;run<92;run++){
 const n=run%5===0?8:6;
 const C=mat(n,(i,j)=>j===(i^1)?f(i%2?-1:1):z);
 const K=mat(n,(i,j)=> i===j?z: run%11===0?z:f((i<j?1:-1)*(((Math.min(i,j)+3)*(Math.max(i,j)+5)+run*7)%13-6),5));
 const D=mm(sc(C,f(-1)),K);
 const rows=[Id(n),mat(n,(i,j)=>i===j?f((i>>1)-2,2):z),mat(n,(i,j)=>i===j&&i<4?u:z)];
 const R=inv(Am(Id(n),mm(T(D),D))),L=inv(Am(Id(n),mm(D,T(D))));
 const psi=Gaussian(K,C)[0],norm=dot(psi,psi),Y=[];
 for(const H of rows){
  const p=Gaussian(K,mm(C,H))[1];
  const par=div(tr(mm(R,mm(T(D),H))),f(2));
  eq(div(dot(psi,p),norm),par);
  const w=p.map((x,j)=>sub(x,mul(par,psi[j])));eq(dot(psi,w),z);Y.push(w);
  le(div(dot(w,w),norm),div(tr(mm(T(H),H)),f(2)));
 }
 for(let i=0;i<rows.length;i++)for(let j=0;j<rows.length;j++){
  eq(div(dot(Y[i],Y[j]),norm),div(tr(mm(mm(R,T(rows[i])),mm(L,rows[j]))),f(2)));
 }
 const p=Gaussian(K,C)[1]; counter.push({F:psi.at(-1),Fp:p.at(-1),A:add(abs(psi.at(-1)),u),Ap:mul(sg(psi.at(-1)),p.at(-1)),pi:div(dot(psi,p),norm)});
}
for(let i=0;i+3<counter.length;i++){
 const t=counter.slice(i,i+3),a=sum(t.map(x=>x.A)),m=div(sum(t.map(x=>x.F)),a);
 const direct=div(sub(sum(t.map(x=>x.Fp)),mul(m,sum(t.map(x=>x.Ap)))),a);
 const eps=sum(t.map(x=>sub(x.Fp,mul(x.pi,x.F))));
 const aeps=sum(t.map(x=>sub(x.Ap,mul(x.pi,x.A))));
 const cov=div(sum(t.map(x=>mul(x.pi,sub(x.F,mul(m,x.A))))),a);
 eq(add(div(sub(eps,mul(m,aeps)),a),cov),direct);
}
for(let j=0;j<47;j++){
 const n=6,C=mat(n,(i,k)=>k===(i^1)?f(i%2?-1:1):z),CK=sc(C,f(-1));
 const K=mat(n,(i,k)=>i===k?z:f((k>i?1:-1)*(i+k+j)%11,7));
 const e=mat(n,(i,k)=>i===0&&k===2?f(j,17):i===2&&k===0?f(-j,17):z);
 const V=mm(CK,K),E=mm(CK,e),U=Am(V,E);
 const RV=inv(Am(Id(n),mm(T(V),V))),RU=inv(Am(Id(n),mm(T(U),U)));
 const UV=mm(RV,T(V)),UU=mm(RU,T(U));
 const L=Am(UU,sc(UV,f(-1)));
 const R=Am(mm(RU,T(E)),sc(mm(RU,mm(Am(mm(T(U),E),mm(T(E),V)),UV)),f(-1)));
 for(let i=0;i<n;i++)for(let k=0;k<n;k++)eq(L[i][k],R[i][k]);
}
console.log({checks,nativeGeometry:'analytic; arithmetic fixtures 92 real skew masses plus 89 moving reference and 47 link-local subtraction tests'});
