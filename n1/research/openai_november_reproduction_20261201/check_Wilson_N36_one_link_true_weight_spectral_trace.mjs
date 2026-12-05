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
console.log(JSON.stringify({checks,N:n,beta:of(beta),mass:of(mass),eta:of(eta),A0:of(A0),Ae:of(Ae),fact:of(fac),rad:of(rad),neutral:of(neutral),free:of(free),delta:of(delta),deltaNeutral:of(deltaNeutral),gap:of(gap)}));
