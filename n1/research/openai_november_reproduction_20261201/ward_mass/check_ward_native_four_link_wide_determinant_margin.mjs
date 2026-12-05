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
  if(!Array.isArray(r.mass)||r.mass.length!==2||r.S!==String(S)||r.cofactorSolves!==1228||r.orientationOffGridChecks!==21||r.axisMinorContractions||r.ext)throw Error("non-four-link or malformed case");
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
 const R=q(2,25), M=q(20n);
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
 const l=xs.map(a=>abs(s(left,a))).reduce((q,u,i,z)=>cmp(u,z[q])<0n?i:q,0);
 const psi=[];
 for(let i=0;i<n;i++){
   const x=xs[i],den=s(R,abs(s(x,c)));
   if(den[0]<=0n)throw Error("node not in disk");
   err=m(err,d(hi([abs(s(left,x)),abs(s(right,x))]),den));
   let h=[Q(1),Q(1)];
   for(let j=0;j<n;j++)if(i!==j)h=M(h,D(V(W,[xs[j],xs[j]]),s(x,xs[j])));
   psi.push(h);
 }
 const I=Array.from({length:7},(_,k)=>{
 const c=v.map(q=>q[k]);
 for(let j=1;j<n;j++)for(let i=n-1;i>=j;i--)c[i]=D(V(c[i],c[i-1]),s(xs[i],xs[i-j]));
 let p=c[n-1];for(let i=n-2;i>=0;i--)p=P(c[i],M(V(W,[xs[i],xs[i]]),p));
 const ek=k===6?m(err,Q(10000)):err;return P(p,[z(ek),ek]);
 });
 const determinant=M(N(P(M(I[4],I[1]),M(I[5],I[0]))),[Q(2),Q(2)]);
 const exact=q=>q.map(String), pretty=x=>Number((x[0]*10n**100n)/x[1])/1e100;
 return {n,err:exact(err),printedError:pretty(err),rows:I.map(x=>x.map(exact)),printedRows:I.map(x=>x.map(pretty)),delta:determinant.map(exact),printedDelta:determinant.map(pretty),
 signs:I.map(x=>x[0][0]>0n?1:x[1][0]<0n?-1:0),deltaPositive:determinant[0][0]>0n};
}
function broadCertificate(rec){
 const data=aggregate(rec);
 if(data.length!==9)throw Error("expected nine genuine four-link masses");
 const a=q(-1,340),b=q(-1,350),bern=certificate(data,a,b),K=10n**120n;
 const R=q(...bern.rawRowRemainder.split("/")),b0=q(...bern.rawDeltaLower.split("/"));
 if(cmp(R,q(241337,10n**28n))>=0n||cmp(b0,q(140238,10n**48n))<=0n)throw Error("broad Bernstein limits");
 const sorted=data.slice().sort((x,y)=>cmp(x.m,y.m)<0n?-1:cmp(x.m,y.m)>0n?1:0);
 const rows=sorted.map(x=>({mass:x.m.map(String),raw:x.f.map(z=>z.map(v=>{if(K%v[1])throw Error("bad original row units");return String(v[0]*(K/v[1]));}))}));
 const panels=[];
 for(let i=0;i<12;i++)panels.push(wardEnclose(rows,[-69,23800],[2,25],20,[-4200+10*i,1428000],[-4200+10*(i+1),1428000]));
 let low=q(1);
 for(const x of panels){const u=q(...x.delta[0]);if(!x.deltaPositive||cmp(u,q(144675,10n**48n))<=0n)throw Error("independent Newton margin");if(cmp(u,low)<0n)low=u;}
 const ab=120n*10n**13n+2n**16n;
 if(cmp(b0,q(96n*ab*ab,10n**75n))<=0n)throw Error("actual normalized reference bound");
 return {bernstein:bern,panels:panels.length,newtonLower:show(low),analyticAbsoluteNormalizerCeiling:String(ab)};
}

import {readFileSync} from 'node:fs';
const data=process.argv.slice(2).flatMap(path=>readFileSync(path,'utf8').trim().split(/\n/).filter(Boolean).map(JSON.parse));
console.log(JSON.stringify(broadCertificate(data),null,2));
