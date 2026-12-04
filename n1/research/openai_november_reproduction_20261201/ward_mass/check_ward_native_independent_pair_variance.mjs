import assert from 'node:assert/strict';
const dot=(x,y)=>x.reduce((a,v,j)=>a+v*y[j],0);
const center=(x,mu)=>x.map((v,i)=>v-mu[i]);
const mul=(B,x)=>B.map(r=>dot(r,x));
const form=(B,x,y)=>dot(x,mul(B,y));
const rows=[[10,3,2],[10,1,-2],[10,-1,-2],[10,-3,2]];
const Bs=[[[1,0,0],[0,-1,3],[0,3,-2]],[[0,1,2],[1,1,0],[2,0,-1]],[[0,4,2],[4,0,0],[2,0,0]]];
const nCases=[2,3,4,5];
let count=0;
for(const B of Bs)for(const C of Bs)for(const n of nCases){
 const m=rows.length,mu=rows[0].map((_,i)=>rows.reduce((a,r)=>a+r[i],0)/m);
 const X=rows.map(r=>center(r,mu));
 const G=X.reduce((a,x)=>a+form(B,mu,x)*form(C,mu,x),0);
 const H=X.reduce((a,x)=>a+X.reduce((s,y)=>s+form(B,x,y)*form(C,x,y),0),0);
 const d=n*(n-1)/2;
 let S=0,SB=0,SC=0,DC=0, z=0;
 function visit(xs){
  if(xs.length<n){for(let j=0;j<m;j++)visit([...xs,j]);return;}
  let ub=0,uc=0, gb=0,gc=0,hb=0,hc=0;
  for(let j=0;j<n;j++){
   gb+=form(B,mu,X[xs[j]]);gc+=form(C,mu,X[xs[j]]);
   for(let k=0;k<j;k++){
    ub+=form(B,rows[xs[j]],rows[xs[k]]);uc+=form(C,rows[xs[j]],rows[xs[k]]);
    hb+=form(B,X[xs[j]],X[xs[k]]);hc+=form(C,X[xs[j]],X[xs[k]]);
   }
  }
  assert.equal(ub,d*form(B,mu,mu)+(n-1)*gb+hb);
  assert.equal(uc,d*form(C,mu,mu)+(n-1)*gc+hc);
  SB+=ub;SC+=uc;
  S+=(ub-d*form(B,mu,mu))*(uc-d*form(C,mu,mu));
  DC+=form(B,rows[xs[0]],rows[xs[0]]);
  count+=2;z++;
 }
 visit([]);
 assert.equal(SB,z*d*form(B,mu,mu));assert.equal(SC,z*d*form(C,mu,mu));
 assert.equal(S,(n-1)**2*n*(z/m)*G+d*(z/(m*m))*H); count+=3;
 if(B===Bs[0]){assert.equal(G,0);assert.notEqual(DC,z*form(B,mu,mu));count+=2;}
}
console.log({count,fixtures:'exact integer enumeration; null drift, mixed and linear drift'});
