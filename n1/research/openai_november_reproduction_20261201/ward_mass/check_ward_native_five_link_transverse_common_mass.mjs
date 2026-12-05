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
function aggregate(records){
 const groups=new Map(),weights=new Map(),S=10n**120n;
 const int=a=>{if(!Array.isArray(a)||a.length!==2)throw Error("bad case interval");const x=a.map(BigInt);if(x[0]>x[1])throw Error("reversed case interval");return x;};
 for(const r of records){
  if(!Array.isArray(r.mass)||r.mass.length!==2||r.S!==String(S)||r.cofactorSolves!==1228||r.orientationOffGridChecks!==21||r.axisMinorContractions!==97||r.ext!=="clock-3-full-Wilson-Haar")throw Error("non-five-link or malformed case");
  const m=q(...r.mass),id=show(m),[i,j,t]=r.case;
  if(r.case.length!==3||![0,1].includes(i)||![0,1].includes(j)||![-1,0,1].includes(t))throw Error("case coordinates");
  if(!groups.has(id))groups.set(id,{m,seen:new Set(),rows:Array.from({length:7},()=>[0n,0n]),w:[0n,0n]});
  const a=groups.get(id),key=r.case.join();if(a.seen.has(key))throw Error("duplicate physical case");a.seen.add(key);
  const wa=int(r.weight);if(wa[0]<=0n)throw Error("nonpositive node");
  if(weights.has(key)){const o=weights.get(key),z=[wa[0]>o[0]?wa[0]:o[0],wa[1]<o[1]?wa[1]:o[1]];if(z[0]>z[1])throw Error("sampled conditional Wilson weights change with mass");weights.set(key,z);}else weights.set(key,wa);
  a.w=[a.w[0]+wa[0],a.w[1]+wa[1]];
  if(r.raw.length!==7||r.weighted.length!==7)throw Error("missing raw rows");
  r.weighted.forEach((v,i)=>{
   const z=int(v),x=int(r.raw[i]),p=x.flatMap(v=>wa.map(w=>v*w));
   if(p.some(w=>w<z[0]*S||w>z[1]*S))throw Error("weighted raw row does not enclose product");
   a.rows[i]=[a.rows[i][0]+z[0],a.rows[i][1]+z[1]];
  });
 }
 return [...groups.values()].map(({m,rows,w,seen})=>{
  if(seen.size!==12||w[0]>S||w[1]<S||rows[6][0]<=0n)throw Error("incomplete physical raw case aggregate");
  return {m,f:rows.map(r=>r.map(x=>q(x,S)))};
 });
}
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






function inspectFive(all,a,b){
 const data=aggregate(all);
 const p=certificate(data,a,b),z=slope(data,a,b),Q=x=>q(...x.split("/"));
 const [L,U]=z.rawPDerivative.map(Q),[A,B]=p.P.map(r=>r.map(Q));
 const lr=[add(a,div(neg(A[1]),U)),add(a,div(neg(A[0]),L))];
 const rr=[sub(b,div(B[1],L)),sub(b,div(B[0],U))];
 const root=[max([lr[0],rr[0]]),min([lr[1],rr[1]])];
 if(cmp(root[0],root[1])>=0)throw Error("inconsistent whole-five slope");
 return {p,slope:z,root:root.map(show),width:show(sub(root[1],root[0]))};
}
// Reusable exact rational interpolation with a holomorphic remainder on the actual target interval.
function wardEnclose(records,c0,r0,M0,left0,right0){
 const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
 function Q(a,b=1n){a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}if(!b)throw Error("zero denominator");const d=g(a,b);return[a/d,b/d];}
 const p=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),z=a=>[-a[0],a[1]],s=(a,b)=>p(a,z(b)),m=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),d=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-a[1]*b[0],abs=a=>a[0]<0n?z(a):a;
 const lo=v=>v.reduce((x,y)=>cmp(x,y)<0n?x:y),hi=v=>v.reduce((x,y)=>cmp(x,y)>0n?x:y);
 const P=(u,v)=>[p(u[0],v[0]),p(u[1],v[1])],N=u=>[z(u[1]),z(u[0])],V=(u,v)=>P(u,N(v)),M=(u,v)=>{const x=u.flatMap(t=>v.map(w=>m(t,w)));return[lo(x),hi(x)];};
 const D=(u,x)=>M(u,[d(Q(1),x),d(Q(1),x)]);
 const left=Q(...left0),right=Q(...right0),c=Q(...c0),R=Q(...r0),B=Q(M0),W=[left,right];
 const S=10n**120n, n=records.length, xs=records.map(x=>Q(...x.mass)),v=records.map(x=>x.raw.map(u=>u.map(t=>Q(t,S))));
 if(cmp(left,right)>=0n||cmp(B,Q(0))<=0n||xs.some((a,i)=>xs.findIndex(b=>!cmp(a,b))!==i))throw Error("bad interpolation nodes");
 let rr=s(R,hi([abs(s(left,c)),abs(s(right,c))]));
 if(rr[0]<=0n)throw Error("target not in disk"); 
 let err=m(B,d(R,rr));
 const l=xs.findIndex(a=>!cmp(a,left));if(l<0)throw Error("left anchor absent");
 const psi=[];
 for(let i=0;i<n;i++){
   const x=xs[i],den=s(R,abs(s(x,c)));
   if(den[0]<=0n)throw Error("node not in disk");
   err=m(err,d(hi([abs(s(left,x)),abs(s(right,x))]),den));
   let h=[Q(1),Q(1)];
   for(let j=0;j<n;j++)if(i!==j)h=M(h,D(V(W,[xs[j],xs[j]]),s(x,xs[j])));
   psi.push(h);
 }
 const I=Array.from({length:7},(_,k)=>{let a=v[l][k];
 for(let i=0;i<n;i++)if(i!==l)a=P(a,M(psi[i],V(v[i][k],v[l][k])));
 const ek=k===6?m(err,Q(10000)):err;return P(a,[z(ek),ek]);});
 const determinant=M(N(P(M(I[4],I[1]),M(I[5],I[0]))),[Q(2),Q(2)]);
 const exact=q=>q.map(String), pretty=x=>Number((x[0]*10n**100n)/x[1])/1e100;
 return {n,err:exact(err),printedError:pretty(err),rows:I.map(x=>x.map(exact)),printedRows:I.map(x=>x.map(pretty)),delta:determinant.map(exact),printedDelta:determinant.map(pretty),
 signs:I.map(x=>x[0][0]>0n?1:x[1][0]<0n?-1:0),deltaPositive:determinant[0][0]>0n};
}

function certifyNativeFive(all){
 const a=q(-2966428,10n**9n),b=q(-2966348,10n**9n),data=aggregate(all),Q=x=>q(...x.split("/"));
 if(data.length!==7)throw Error("expected exactly seven original five-link masses");
 const t=inspectFive(all,a,b),wide=certificate(data,q(-29668,10n**7n),q(-29660,10n**7n));
 const bin=(arr,l,u,n)=>cmp(Q(arr[0]),q(l,10n**BigInt(n)))>0n&&cmp(Q(arr[1]),q(u,10n**BigInt(n)))<0n;
 if(!bin(t.p.P[0],-144439,-144437,55)||!bin(t.p.P[1],147243,147245,55)||!bin(t.slope.rawPDerivative,278018,451187,48))throw Error("original five-link P bins");
 if(cmp(Q(t.p.rawRowRemainder),q(655,10n**33n))>=0n||cmp(Q(t.slope.rawRowDerivativeError),q(2845,10n**26n))>=0n)throw Error("contour and derivative majorants");
 if(cmp(Q(wide.rawDeltaLower),q(184238,10n**48n))<=0n)throw Error("wide chart determinant lower");
 const C=10n**120n;
 const rows=data.map(x=>({mass:x.m.map(String),raw:x.f.map(a=>a.map(y=>{if(C%y[1])throw Error("bad case units");return String(y[0]*(C/y[1]));}))}));
 const v=wardEnclose(rows,[-2966388,1000000000],[2,25],265,[-2966428,1000000000],[-2966348,1000000000]);
 if(!v.deltaPositive||cmp(q(...v.delta[0]),q(184238,10n**48n))<=0n||cmp(q(...v.delta[1]),q(184240,10n**48n))>=0n)throw Error("independent delta enclosure");
 const [lo,hi]=t.root.map(Q),old=[q(-2925869917888,10n**15n),q(-2925869917540,10n**15n)];
 if(cmp(lo,q(-29663959871n,10n**13n))<=0n||cmp(hi,q(-29663806347n,10n**13n))>=0n)throw Error("root interval bin");
 const gap=[sub(old[0],hi),sub(old[1],lo)];
 if(cmp(gap[0],q(40510,10n**9n))<=0n||cmp(gap[1],q(40527,10n**9n))>=0n)throw Error("shift interval");
 const amax=6n*265n*10n**13n+2n**20n;
 if(cmp(Q(wide.rawDeltaLower),q(72n*amax**2n,10n**77n))<=0n)throw Error("absolute-law bound");
 return {restrictedFive:t,wide,independent:v,differenceFourMinusFive:gap.map(show)};
}
import {readFileSync} from 'node:fs';
const all=process.argv.slice(2).flatMap(p=>readFileSync(p,'utf8').trim().split(/\n/g).filter(Boolean).map(JSON.parse));
console.log(JSON.stringify(certifyNativeFive(all),null,2));
