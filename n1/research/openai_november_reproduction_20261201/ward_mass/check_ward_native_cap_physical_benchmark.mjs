// Both cap signs retained. Integer intervals in units of 10^-55.
const S=10n**55n, I=(a,b=a)=>[a,b], c=n=>I(BigInt(n)*S);
const fd=(a,b)=>{if(b<0)return fd(-a,-b);let q=a/b;return a%b<0?q-1n:q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const add=(a,b)=>I(a[0]+b[0],a[1]+b[1]), ng=a=>I(-a[1],-a[0]), sub=(a,b)=>add(a,ng(b));
const mul=(a,b)=>{const z=a.flatMap(x=>b.map(y=>x*y));return I(fd(min(z),S),cd(max(z),S))};
const rat=(a,b)=>I(fd(a*S,b),cd(a*S,b));
const id=(a,b)=>{b=BigInt(b);return I(fd(a[0],b),cd(a[1],b))};
const div=(a,b)=>{if(b[0]<=0n)throw Error('not positive');const z=a.flatMap(x=>b.map(y=>rat(x,y)));return I(min(z.map(q=>q[0])),max(z.map(q=>q[1])))};
const sc=(a,b)=>mul(a,c(b)), widen=(a,x)=>I(a[0]-x,a[1]+x);
const sum=a=>a.reduce(add,c(0));
function atan(n){let z=c(0);n=BigInt(n);for(let j=0;j<100;j++)z=add(z,rat((-1n)**BigInt(j),BigInt(2*j+1)*n**BigInt(2*j+1)));return widen(z,1n);}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
let beta=c(0), t=rat(5n,7n);
for(let j=0;j<230;j++){beta=add(beta,id(t,2*j+1));t=mul(t,rat(25n,49n));}
beta=sc(widen(beta,1n),16);
let rho=c(0);t=rat(1n,56n);
for(let j=0;j<20;j++){rho=add(rho,t);t=mul(t,rat(BigInt((2*j+1)**2),BigInt(56**2*(2*j+2)*(2*j+3))));}
rho=widen(rho,1n); const u=mul(rho,rho),rho3=mul(u,rho);
const moment=(a,s=0)=>widen(sum(a.map((x,j)=>id(x,3+2*s+2*j))),10n**25n);
const cv=(a,b)=>{const z=Array(a.length+b.length-1).fill(c(0));a.forEach((x,i)=>b.forEach((y,j)=>{z[i+j]=add(z[i+j],mul(x,y));}));return z};
function polySin(a2){let t=c(1), z=[t]; for(let j=1;j<=24;j++){t=id(mul(t,ng(a2)),(2*j)*(2*j+1));z.push(t)}return z}
const sine=polySin(u);
function phase(sign){
 let t=c(1),x=[c(0)];
 for(let j=1;j<=14;j++){t=id(mul(t,ng(u)),(2*j)*(2*j-1));x.push(mul(sc(beta,sign),t))}
 let e=[c(1)],p=e;
 for(let j=1;j<=12;j++){p=cv(p,x).map(v=>id(v,j));e=p.map((v,i)=>add(v,e[i]??c(0)))}
 return e;
}
const norm=div(sc(rho3,2),pi);
const ang=[1,-1].map(k=>{
 const weighted=cv(sine,phase(k)), den=cv(weighted,sine), m=moment(den), b=id(mul(u,div(moment(den,1),m)),6);
 return {weighted,b,m4:mul(mul(u,u),div(moment(den,2),m)),A:mul(mul(norm,m),k===1?c(1):rat(1n,36n**8n))};
});
function bessel(d,x){
 const h=id(x,2);let t=c(1), q=mul(h,h);
 for(let j=1;j<=d;j++)t=id(mul(t,h),j);
 let v=t;for(let j=1;j<=160;j++){t=id(mul(t,q),j*(d+j));v=add(v,t);}
 const tail=sc(id(mul(t,q),161*(d+161)),2);
 return I(v[0],v[1]+tail[1]);
}
const s=sc(beta,2), I_s=Array.from({length:130},(_,d)=>bessel(d,s));
function fmt(x){return x.map(q=>Number(q)/Number(S))}
function w(d,k){
 let b=div(I_s[d],mul(s,s));
 if(k===1)b=add(div(I_s[d+1],mul(s,s)),div(sc(I_s[d],d-2),mul(s,mul(s,s))));
 b=sc(b,2*d);return id(sc(mul(b,b),d*d-1),3);
}
const samples=[];
for(const k of [0,1]){
 let native=c(0),comp=c(0),budget=c(0),exact=c(0),near=c(0),far=c(0),comp2=c(0),budget2=c(0);
 for(let d=2;d<128;d++){
  const wt=w(d,k),sign=d%2?1:-1;
  const lam=div(sc(bessel(d,beta),2),sc(beta,36**4));
  native=add(native,mul(wt,lam));
  for(let i=0;i<2;i++){
   const {weighted,b,A,m4}=ang[i], ph=i===0?c(1):rat(1n,36n**8n), eps=i===0?1:sign;
   const y=sc(b,d*d-1), H=div(c(1),add(c(1),y)), kdiff=sub(c(1),H), J=mul(H,mul(kdiff,kdiff));
   const eps4=div(m4,sc(b,90)), eta=div(m4,sc(mul(b,b),120)), B=sub(sub(eta,c(1)),sc(eps4,3));
   const H2=add(H,sub(mul(B,J),mul(eps4,mul(kdiff,mul(H,H)))));
   const J2=mul(J,kdiff);
   if(H2[0]<=0n)throw Error('positive second-order comparator');
   comp2=add(comp2,sc(mul(wt,mul(A,H2)),eps));budget2=add(budget2,sc(mul(wt,mul(A,J2)),38));
   comp=add(comp,sc(mul(wt,mul(A,H)),eps));
   budget=add(budget,sc(mul(wt,mul(A,J)),7));
   const a=mul(mul(norm,ph),moment(cv(weighted,polySin(sc(u,d*d)))));
   if(i===0)near=add(near,mul(wt,a));else far=add(far,sc(mul(wt,a),sign));
   exact=add(exact,sc(mul(wt,a),eps));
  }
 }
 const tailUpper=cd(w(128,k)[1]*32n,31n);
 native=widen(native,tailUpper);
 // Since cap mass <=1, differentiate only tail bounds, not rounded terminal masses.
 comp=widen(comp,2n*tailUpper);comp2=widen(comp2,2n*tailUpper);budget2=widen(budget2,76n*tailUpper);exact=widen(exact,2n*tailUpper);
 budget=widen(budget,14n*tailUpper);near=widen(near,tailUpper);far=widen(far,tailUpper);
 const ans={k,comp2:fmt(div(comp2,native)),budget2:fmt(div(budget2,native)),error2:fmt(div(sub(exact,comp2),native)),b:ang.map(a=>fmt(a.b)),A:ang.map(a=>fmt(a.A)),native:fmt(native),near:fmt(div(near,native)),far:fmt(div(far,native)),comp:fmt(div(comp,native)),budget:fmt(div(budget,native)),exact:fmt(div(exact,native)),error:fmt(div(sub(exact,comp),native)),exactI:div(exact,native).map(String), errorI:div(sub(exact,comp),native).map(String)};
 if(exact[0]<=0n||(k===0?far[1]>=0n:far[0]<=0n)||sub(comp,exact)[0]<=0n||sub(comp,exact)[1]>=budget[0])throw Error('sign/bound');
 const err2=sub(exact,comp2);if(max(err2.map(v=>v<0n?-v:v))>=budget2[0])throw Error('second-order bound');samples.push(ans);
}
console.log(samples);
