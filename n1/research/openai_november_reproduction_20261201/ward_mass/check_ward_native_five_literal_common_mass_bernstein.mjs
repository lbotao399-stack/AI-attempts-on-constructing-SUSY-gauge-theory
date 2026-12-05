// Exact rational interval certificate for Delta on an arbitrary closed target subinterval.
// CLI: node this.mjs lowerNumer lowerDenom upperNumer upperDenom MASS_RECORDS.jsonl ...
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("zero rational denom");if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return[a/d,b/d];}
const neg=a=>[-a[0],a[1]], add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), sub=(a,b)=>add(a,neg(b)), mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]), div=(a,b)=>q(a[0]*b[1],a[1]*b[0]), cmp=(a,b)=>a[0]*b[1]-b[0]*a[1], zero=q(0),one=q(1),two=q(2),ab=a=>a[0]<0n?neg(a):a;
const min=a=>a.reduce((x,y)=>cmp(x,y)<0n?x:y),max=a=>a.reduce((x,y)=>cmp(x,y)>0n?x:y);
const ia=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])], ix=(x,c)=>c[0]<0n?[mul(x[1],c),mul(x[0],c)]:[mul(x[0],c),mul(x[1],c)];
const im=(x,y)=>{const z=x.flatMap(a=>y.map(b=>mul(a,b)));return[min(z),max(z)];};
const is=(x,y)=>ia(x,ix(y,q(-1)));
const show=x=>String(x[0])+"/"+String(x[1]);
function mulLin(p,a,b){let r=Array.from({length:p.length+1},()=>zero);p.forEach((c,i)=>{r[i]=add(r[i],mul(c,a));r[i+1]=add(r[i+1],mul(c,b));});return r;}
function bin(n,j){let z=1n;for(let a=1;a<=j;a++)z=z*BigInt(n-a+1)/BigInt(a);return z;}
function bern(p,d){return Array.from({length:d+1},(_,i)=>p.slice(0,i+1).reduce((z,a,j)=>add(z,mul(a,q(bin(i,j),bin(d,j)))),zero));}
function certificate(data,a,b){
 const R=q(2,25), M=q(265);
 if(cmp(a,b)>=0)throw Error("bad target");
 const D=sub(b,a), h=div(D,two),c=div(add(a,b),two);
 if(cmp(c,q(-3,1000))<0||cmp(c,q(-7,2500))>0||cmp(h,R)>=0)throw Error("outside audited center range");
 const ids=data.map(x=>show(x.m)),n=ids.length,d=n-1;
 if(n<2||new Set(ids).size!==n)throw Error("duplicate or missing nodes");
 let err=div(mul(M,R),sub(R,h)),npoly=[one],point=one;
 for(const {m} of data){
  const gap=sub(R,ab(sub(m,c)));if(gap[0]<=0n)throw Error("node outside analytic disk");
  err=div(err,gap);
  npoly=mulLin(npoly,sub(a,m),D);
  point=mul(point,max([ab(sub(a,m)),ab(sub(b,m))]));
 }
 err=mul(err,min([point,max(bern(npoly,n).map(ab))]));
 const W=data.map((v,i)=>{
   let L=[one];
   for(let j=0;j<n;j++)if(j!==i){const u=data[j].m,den=sub(v.m,u);L=mulLin(L,div(sub(a,u),den),div(D,den));}
   return bern(L,d);
 });
 const lows=[0,1,4,5].map((j,i)=>{
  const s=i%2===0?one:q(-1);
  const coeff=Array.from({length:n},(_,k)=>data.reduce((u,v,l)=>ia(u,ix(v.f[j],mul(s,W[l][k]))),[zero,zero]));
  return sub(min(coeff.map(q=>q[0])),err);
 });
 const rootEnd=(m)=>{const v=data.find(v=>cmp(v.m,m)===0n);if(!v)throw Error("target endpoints must have measured native signs");return ix(is(im(v.f[1],v.f[2]),im(v.f[0],v.f[3])),two);};
 const L=rootEnd(a),U=rootEnd(b);
 if(L[1][0]>=0n||U[0][0]<=0n)throw Error("native strict P signs not bracketed as required");
 if(lows.some(v=>v[0]<=0n))throw Error("delta not certified; remainder="+show(err)+"; row lows="+lows.map(show).join(" "));
 const delta=mul(two,add(mul(lows[2],lows[1]),mul(lows[3],lows[0])));
 return {nodes:n,bareMassBracket:[show(a),show(b)],rawRowRemainder:show(err),rawSignedRowLowerBounds:lows.map(show),rawDeltaLower:show(delta),P:[L.map(show),U.map(show)]};
}

function slope(data,a,b){
 const R=q(2,25),M=q(265),D=sub(b,a),h=div(D,two),c=div(add(a,b),two),n=data.length,j=n-1;
 if(cmp(a,b)>=0||h[0]<=0n||cmp(h,R)>=0||cmp(c,q(-3,1000))<0||cmp(c,q(-7,2500))>0||n<2)throw Error('not in checked contour chart');
 let C=mul(R,M),p=[one];
 for(const v of data){
  const gap=sub(R,ab(sub(v.m,c)));if(gap[0]<=0n)throw Error("data outside contour disk");
  C=div(C,gap);p=mulLin(p,sub(a,v.m),D);
 }
 const diff=(B,d)=>Array.from({length:d},(_,k)=>mul(div(q(d),D),sub(B[k+1],B[k])));
 const b0=bern(p,n),b1=diff(b0,n),D0=sub(R,h),D1=mul(D0,D0);
 const e0=mul(C,div(max(b0.map(ab)),D0));
 const e1=mul(C,add(div(max(b1.map(ab)),D0),div(max(b0.map(ab)),D1)));
 const W=data.map((v,i)=>{
  let p=[one];for(let k=0;k<n;k++)if(k!==i){const z=data[k].m,den=sub(v.m,z);p=mulLin(p,div(sub(a,z),den),div(D,den));}
  const b=bern(p,j);return[b,diff(b,j)];
 });
 function row(i,t){
  const coeff=Array.from({length:n-t},(_,k)=>data.reduce((u,v,l)=>ia(u,ix(v.f[i],W[l][t][k])),[zero,zero]));
  const e=t?e1:e0;return[sub(min(coeff.map(x=>x[0])),e),add(max(coeff.map(x=>x[1])),e)];
 }
 const f=[0,1,2,3].map(i=>row(i,0)),g=[0,1,2,3].map(i=>row(i,1));
 const gP=ix(is(ia(im(f[1],g[2]),im(g[1],f[2])),ia(im(f[0],g[3]),im(g[0],f[3]))),two);
 if(gP[0][0]<=0n)throw Error("native P' not proved positive");
 return {bracket:[show(a),show(b)],n,rawRowError:show(e0),rawRowDerivativeError:show(e1),rawPDerivative:gP.map(show)};
}







function inspectLiteral(res){
 const data=res.map(r=>({m:q(...r.mass),f:r.rows.map(w=>w.map(i=>q(i,r.scale)))}));
 let out=[];
 for(const a of data.filter(x=>x.f.length===6))for(const b of data.filter(x=>x.f.length===6)){
  if(cmp(a.m,b.m)>=0)continue;
  let ce, sl,iso;
  try{ce=certificate(data,a.m,b.m)}catch(e){continue;}
  try{
   sl=slope(data,a.m,b.m);
   const Q=x=>q(...x.split("/")),[L,U]=sl.rawPDerivative.map(Q),[A,B]=ce.P.map(i=>i.map(Q));
   const lr=[add(a.m,div(neg(A[1]),U)),add(a.m,div(neg(A[0]),L))];
   const rr=[sub(b.m,div(B[1],L)),sub(b.m,div(B[0],U))];
   const root=[max([lr[0],rr[0]]),min([lr[1],rr[1]])];
   if(cmp(root[0],root[1])>=0)throw Error("inconsistent whole-five slope");
   iso={root:root.map(show),width:show(sub(root[1],root[0]))};
  }catch(e){sl={status:String(e)};}
  out.push({ce,sl,iso});
 }
 return out;
}

import fs from 'node:fs';
const rows=process.argv.slice(2).flatMap(f=>fs.readFileSync(f,'utf8').trim().split('\n').filter(Boolean).map(JSON.parse));
if(rows.length<4||new Set(rows.map(r=>r.mass.join('/'))).size!==rows.length) throw Error("need distinct complete mass tables from literal aggregator");
console.log(JSON.stringify(inspectLiteral(rows),null,2));

