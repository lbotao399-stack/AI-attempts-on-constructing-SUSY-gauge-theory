const S=10n**24n, floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ceil=(a,b)=>-floor(-a,b);
const v=(n,d=1n)=>[floor(n*S,d),ceil(n*S,d)],zero=v(0n),one=v(1n);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b));
const set=(l,u)=>[l,u], lo=a=>a.reduce((x,y)=>x<y?x:y),hi=a=>a.reduce((x,y)=>x>y?x:y);
const mul=(a,b)=>{const x=a.flatMap(y=>b.map(z=>y*z));return set(floor(lo(x),S),ceil(hi(x),S));};
const sc=(a,k)=>k>=0n?[a[0]*k,a[1]*k]:[a[1]*k,a[0]*k],di=(a,k)=>[floor(a[0],k),ceil(a[1],k)];
const sq=a=>{let x=a.map(z=>z*z);return [a[0]<=0n&&a[1]>=0n?0n:floor(lo(x),S),ceil(hi(x),S)];};
const div=(a,b)=>{if(b[0]<=0n)throw Error("positive denominator");return [lo(a.flatMap(x=>b.map(y=>floor(x*S,y)))),hi(a.flatMap(x=>b.map(y=>ceil(x*S,y))))];};
let checks=0;const ck=(q,s)=>{if(!q)throw Error(s);checks++;};
function atan(k,J){let t=zero;for(let j=0n;j<BigInt(J);j++)t=add(t,sc(v(1n,(2n*j+1n)*k**(2n*j+1n)),j%2n?-1n:1n));let z=BigInt(J),r=v(1n,(2n*z+1n)*k**(2n*z+1n));return add(t,J%2?[-r[1],0n]:[0n,r[1]]);}
const pi=sub(sc(atan(5n,30),16n),sc(atan(239n,15),4n));
function cos(x){const y=sq(x);let a=one,t=one;for(let j=1n;j<=24n;j++){t=di(mul(t,y),(2n*j-1n)*2n*j);a=add(a,sc(t,j%2n?-1n:1n));}
return add(a,[-di(mul(t,y),2450n)[1],0n]);}
const n=36, V=36n**4n, mass=v(-1n,344n), eta=v(1n,19n),e2=sq(eta);
const xs=Array.from({length:19},(_,i)=>cos(di(sc(pi,BigInt(2*i)),36n))), ts=Array.from({length:18},(_,i)=>cos(di(sc(pi,BigInt(2*i+1)),36n))), sn=x=>sub(one,sq(x)), ss=xs.map(sn),tt=ts.map(sn);
let q=zero,h=zero,q2=zero,h2=zero,h0=zero,ct=0n;
const wx=i=>i===0||i===18?1n:2n;
for(let i=0;i<19;i++)for(let j=0;j<19;j++)for(let k=j;k<19;k++)for(let t=0;t<18;t++){
 const g=2n*wx(i)*wx(j)*wx(k)*(j===k?1n:2n);ct+=g;
 const A=sub(add(v(4n),mass),add(add(xs[i],xs[j]),add(xs[k],ts[t]))), E=add(sq(A),add(add(ss[i],ss[j]),add(ss[k],tt[t])));
 const B=sub(mul(A,xs[i]),ss[i]),r=div(one,add(E,e2)),r2=sq(r);
 q=add(q,sc(r,g));h=add(h,sc(mul(B,r),g));q2=add(q2,sc(r2,g));h2=add(h2,sc(mul(B,r2),g));h0=add(h0,sc(div(B,E),g));
}
ck(ct===V,"entire original AP Fourier mesh");
[q,h,q2,h2,h0]=[q,h,q2,h2,h0].map(x=>di(x,V));
const A0=add(h0,sq(h0)), Ae=add(add(h,sq(h)),mul(e2,sq(q)));
const fac=sc(sub(sub(sq(q),mul(add(one,sc(h,2n)),h2)),sc(mul(mul(e2,q),q2),2n)),8n);
ck(A0[1]<0n&&A0[0]>-S/4n,"nonflat physical Pf positive");
ck(Ae[1]<0n&&sc(neg(Ae),4n)[1]<v(1n,15n)[0],"convergent radial denominator");
ck(fac[0]>v(234n,10000n)[0]&&fac[1]<v(237n,10000n)[1],"strict positive true relative trace derivative");
const x=v(5n,7n),x2=sq(x);let t=x,log=zero;
for(let j=0n;j<102n;j++){log=add(log,di(t,2n*j+1n));t=mul(t,x2);}
const beta=sc(add(log,[0n,div(di(t,205n),sub(one,x2))[1]]),16n); // 4 log36=16 atanh(5/7)
const z2=sq(sc(beta,6n));let ik=one;const ma=[];
for(let k=0n;k<=11n;k++){
 if(k)ik=di(sc(ik,2n*k+1n),2n*k+2n);
 let t=ik,sum=t;
 for(let j=0n;j<160n;j++){t=di(mul(t,z2),(2n*j+2n)*(2n*j+2n*k+4n));sum=add(sum,t);}
 ck(z2[1]*10n<S*322n*(324n+2n*k),"actual radial positive series tail ratio");
 ma.push(sc(add(sum,[0n,ceil(t[1],9n)]),4n**k));
}
const z0=ma[0],M=ma.map(a=>div(a,z0)),den=add(one,add(sc(mul(A0,M[1]),2n),mul(sq(A0),M[2])));
let num=zero,neutral=zero,pow=one;
for(let j=0;j<=8;j++){
 num=add(num,mul(pow,add(M[j+1],add(sc(mul(A0,M[j+2]),2n),mul(sq(A0),M[j+3])))));
 neutral=add(neutral,mul(pow,M[j+1]));pow=mul(pow,neg(Ae));
}
const tr=v(60n,14n*15n**9n);num=add(num,[0n,tr[1]]);neutral=add(neutral,[0n,tr[1]]);
const rad=div(num,den),delta=mul(fac,rad),deltaNeutral=mul(fac,neutral),gap=sub(deltaNeutral,delta),free=sc(q,12n*V);
ck(delta[0]>v(31n,10000n)[0]&&delta[1]<v(34n,10000n)[1],"strict true full-Haar trace correction");
ck(gap[0]>v(8n,1000000n)[0]&&gap[1]<v(10n,1000000n)[1],"separation from incorrectly Pf-neutral trace");
const of=s=>s.map(x=>Number(x)/Number(S));

function isq(a){if(a<0n)throw Error("negative sqrt");if(a<2n)return a;let x=1n<<BigInt((a.toString(2).length+1)>>1);for(;;){const y=(x+a/x)>>1n;if(y>=x)return x;x=y;}}
const sqr=(a)=>[isq(a[0]*S),isq(a[1]*S)+1n];
function powI(a,k){let r=one;while(k){if(k&1)r=mul(r,a);k>>=1;a=sq(a);}return r;}
let fa=zero, fb=zero, spatial=0n;
for(let i=0;i<19;i++)for(let j=i;j<19;j++)for(let k=j;k<19;k++){
 const g=wx(i)*wx(j)*wx(k)*BigInt(i===k?1:i===j||j===k?3:6);spatial+=g;
 const B=sub(add(v(4n),mass),add(add(xs[i],xs[j]),xs[k])), H=add(add(sq(B),one),add(add(ss[i],ss[j]),ss[k]));
 for(let it=0;it<2;it++){
  const c=it?add(H,e2):H, d=sqr(sub(sq(c),sc(sq(B),4n)));
  const rr=div(sc(B,2n),add(c,d)), y=powI(rr,18), F=div(y,mul(B,add(one,sq(y))));
  if(it)fb=add(fb,sc(F,g));else fa=add(fa,sc(F,g));
 }
}
ck(spatial===36n**3n,"full original spatial reflection multiplicity");
fa=di(fa,spatial);fb=di(fb,spatial);
ck(fa[0]>fb[1]&&fb[0]>0n,"direct exact AP midpoint sign and strict regulator residual");
let bei=div(v(8n,3n),pi);const A=[];
for(let k=0n;k<=2n;k++){
 if(k)bei=di(sc(bei,2n*k+2n),2n*k+3n);
 let t=bei,sum=t;
 for(let j=0n;j<160n;j++){t=di(mul(t,z2),(2n*j+2n)*(2n*j+2n*k+5n));sum=add(sum,t);}
 ck(z2[1]*10n<S*322n*(325n+2n*k),"true marked Haar radial series tail");
 A.push(div(sc(add(sum,[0n,ceil(t[1],9n)]),4n**k),z0));
}
const mark=div(add(A[0],add(sc(mul(A0,A[1]),2n),mul(sq(A0),A[2]))),den);
const xi=sc(sq(fa),5n), lower=div(powI(sub(one,xi),4),powI(add(one,xi),4)), upper=div(one,lower);
ck(h0[0]>v(-1n,64n)[0]&&xi[1]<v(1n,100n)[0],"uniform exact joint Pf comparison");
const mark2=mul(sq(mark),[lower[0],upper[1]]);
const cor0=di(mul(fa,mark2),16n),corEta=di(mul(fb,mark2),16n),res=di(mul(sub(fa,fb),mark2),16n);
ck(res[0]>0n&&corEta[0]>0n,"true signed literal and physical regulator residual nonzero");

let gA=[zero,zero],gB=[zero,zero],cg=0n;
for(let i=0;i<19;i++)for(let j=0;j<19;j++)for(let k=0;k<19;k++){
 const g=wx(i)*wx(j)*wx(k);cg+=g;
 const B=sub(add(v(4n),mass),add(add(xs[i],xs[j]),xs[k])), A=add(add(sq(B),one),add(add(ss[i],ss[j]),ss[k]));
 for(let u=0;u<2;u++){
  const x=u?add(A,e2):A,d=sqr(sub(sq(x),sc(sq(B),4n))),rr=div(sc(B,2n),add(x,d));
  const yy=powI(rr,18),f=div(yy,mul(B,add(one,sq(yy))));
  gA[u]=add(gA[u],sc(mul(f,xs[j]),g));gB[u]=add(gB[u],sc(mul(f,mul(xs[i],xs[j])),g));
 }
}
ck(cg===36n**3n,"full spatial endpoint Fourier multipliers");
gA=gA.map(x=>di(x,cg));gB=gB.map(x=>di(x,cg));
const zz=sc(beta,6n);let oi=one;const O=[];
for(let k=0n;k<=11n;k++){
 if(k)oi=di(sc(oi,2n*k+1n),2n*k+2n);
 let t=di(mul(oi,zz),2n*k+4n),sum=t;
 for(let j=0n;j<160n;j++){t=di(mul(t,z2),(2n*j+2n)*(2n*j+2n*k+6n));sum=add(sum,t);}
 ck(z2[1]*10n<S*322n*(326n+2n*k),"odd physical Haar moment tail");
 O.push(div(sc(add(sum,[0n,ceil(t[1],9n)]),4n**k),z0));
}
const br=[];
for(const Az of [A0,Ae]){
 let n=zero, pp=one;
 for(let j=0;j<=8;j++){
  n=add(n,mul(pp,add(O[j+1],add(sc(mul(A0,O[j+2]),2n),mul(sq(A0),O[j+3])))));
  pp=mul(pp,neg(Az));
 }
 const tail=v(60n,14n*15n**9n);
 br.push(div(di(add(n,[-tail[1],tail[1]]),2n),den));
}
ck(sc(neg(A0),4n)[1]<v(1n,15n)[0],"true radial odd geometric remainder");
ck(fa[1]<v(1n,10000n)[0]&&h0[0]>v(-1n,64n)[0]&&add(neg(h),mul(eta,q))[1]<v(1n,42n)[0],"actual local spin/color inverse Neumann constants");
const directConst=di(sc(mul(sq(fa),sq(br[0])),4n),3n), L=[];
for(let t=0;t<2;t++){
 const k=t?fb:fa, scat=di(mul(mul(k,add(sq(gA[t]),sq(gB[t]))),sq(br[t])),3n);
 L.push(di(add(mul(k,directConst),scat),16n));
}
const err=sc(powI(fa,5),100n), pd=sc(sq(fa),28n), Z=[sub(one,pd)[0],add(one,pd)[1]];
const J0=div(add(L[0],[-err[1],err[1]]),Z), Jeta=div(add(L[1],[-err[1],err[1]]),Z);
const diff=div(add(sub(L[0],L[1]),[-2n*err[1],2n*err[1]]),Z);
ck(J0[0]>0n&&Jeta[0]>0n&&diff[0]>0n,"full all-orientation signed current and regulator residual");

const pLo=sub(one,pd),pHi=add(one,pd),Rlo=div(pLo,pHi),Rhi=div(pHi,pLo),R=[Rlo[0],Rhi[1]];
const prodSin=sq(mark), sin2=di(div(add(M[1],add(sc(mul(A0,M[2]),2n),mul(sq(A0),M[3]))),den),4n);
const W2=mul(sq(sin2),R),baseVar=di(sq(sin2),3n);
const meanDB=mul(sub(Rhi,one),di(prodSin,2n)),vD=sub(mul(baseVar,R),[0n,sq(meanDB)[1]]);
const errRaw=di(powI(fa,3),3n);
const errNeg=mul(errRaw,mul(prodSin,R)),baseNeg=di(mul(mul(fa,prodSin),R),64n);
const negPart=add(baseNeg,[-errNeg[1],errNeg[1]]);
const errCov=mul(errRaw,add(W2,mul(mul(prodSin,R),meanDB)));
const covJ=add(di(mul(fa,vD),16n),[-errCov[1],errCov[1]]);
const covR=add(di(mul(sub(fa,fb),vD),16n),[-2n*errCov[1],2n*errCov[1]]);
const linJ=div(J0,mul(sq(fa),covJ)),linRes=div(diff,mul(sq(fa),covR));
ck(negPart[0]>v(98n,10n**10n)[0]&&negPart[1]<v(100n,10n**10n)[1],"actual negative full angular part much larger than signed mean");
ck(covJ[0]>0n&&covR[0]>0n,"original law true dipole sensitivity sign");

const tilt=sc(sq(fa),50n), tErr=di(sc(mul(fa,sq(tilt)),3n),10n);
const after0=add(sub(J0,mul(tilt,covJ)),[-tErr[1],tErr[1]]);
const afterR=add(sub(diff,mul(tilt,covR)),[-tErr[1],tErr[1]]);
ck(after0[1]<0n&&afterR[1]<0n,"rigorous finite N36 comparison tilt reverses both signs");
console.log(JSON.stringify({checks,negPart:of(negPart),covJ:of(covJ),covResidual:of(covR),linearThresholdJ:of(linJ),linearThresholdResidual:of(linRes),tilt:of(tilt),comparativeTiltJ:of(after0),comparativeTiltResidual:of(afterR)}));
