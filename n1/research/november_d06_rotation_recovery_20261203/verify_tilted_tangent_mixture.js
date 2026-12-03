"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a};
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);ck(b!==0n,"den");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]}, A=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), N=a=>[-a[0],a[1]], S=(a,b)=>A(a,N(b)), M=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), D=(a,b)=>Q(a[0]*b[1],a[1]*b[0]), E=(a,b)=>a[0]===b[0]&&a[1]===b[1], LT=(a,b)=>a[0]*b[1]<b[0]*a[1], LE=(a,b)=>a[0]*b[1]<=b[0]*a[1], SQ=a=>M(a,a);
function green(n,lam){let h=n/2,c=A(lam,Q(2)),a=[Q(1),D(c,Q(2))],b=[Q(0),Q(-1,2)];
 for(let j=1;j<=h;j++){a.push(S(M(c,a[j]),a[j-1]));b.push(S(M(c,b[j]),b[j-1]))}
 let g0=D(S(b[h-1],b[h+1]),S(a[h+1],a[h-1])),v=a.map((x,j)=>A(M(x,g0),b[j]));
 return i=>{i=(i%n+n)%n;return v[Math.min(i,n-i)]};
}
const letters=[-1,2,2,3,3],perm=a=>a.length?a.flatMap((v,i)=>perm(a.slice(0,i).concat(a.slice(i+1))).map(p=>[v,...p])):[[]],paths=[...new Map(perm(letters).map(x=>[x.join(","),x])).values()];
ck(paths.length===30,"30 monotone routes");
const P=[2,3,-1,2,3],R=[3,2,-1,2,3];
function mode(w){let x=[0,0,0],b=[0n,0n,0n];for(let e of w){let i=Math.abs(e)-1,s=Math.sign(e),y=x.slice();y[i]+=s;let z=s>0?x:y,ph=z[1]%2===0?1n:-1n;b[i]+=BigInt(s)*ph;x=y;}ck(x[0]===-1&&x[1]===2&&x[2]===2,"common path endpoint");return b}
const bp=mode(P),bq=mode(R),delta=bp.map((v,i)=>v-bq[i]);ck(delta[0]===0n&&delta[1]===0n&&delta[2]===-2n,"explicit spatial π-mode witness");
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n);
let recurrence=0,modechecks=0,four=0,mix=0,calibrate=0;
for(let n=12;n<=36;n+=6)for(let l=1;l<=6;l++){
 const lam=Q(l),g=green(n,lam);
 for(let t=0;t<n;t++){ck(E(S(M(A(lam,Q(2)),g(t)),A(g(t-1),g(t+1))),Q(t===0?1:0))&&LT(Q(0),g(t)),"positive periodic Green inverse");recurrence++}
 if(l!==4)continue;
 const g0=g(0),g3=g(3),v=(x,y)=>S(M(g0,Q(dot(x,x)+dot(y,y))),M(g3,Q(2n*dot(x,y))));
 let diff=S(A(v(bp,bp),v(bq,bq)),A(v(bp,bq),v(bq,bp)));
 ck(E(diff,M(Q(-2n*dot(delta,delta)),g3))&&LT(diff,Q(0)),"four-label variance identity");four++;
 let vals=[];for(let p of paths)for(let q of paths){let a=mode(p),b=mode(q),gvar=v(a,b);ck(LE(Q(0),gvar),"mode variance");vals.push(gvar);modechecks++}
 for(let p=1;p<=5;p++){
  let sig=vals.map(v=>A(v,Q(4,p))),mean=D(sig.reduce(A,Q(0)),Q(sig.length)),mean2=D(sig.reduce((a,b)=>A(a,SQ(b)),Q(0)),Q(sig.length)),varr=S(mean2,SQ(mean)),ratio=M(Q(5,3),D(mean2,SQ(mean)));
  ck(LT(Q(0),varr)&&LT(Q(5,3),ratio),"strict mixture kurtosis");
  let Mlow=M(Q(4),g3);ck(LE(D(SQ(Mlow),Q(900*900)),varr),"label variance quantitative floor");mix++;
  const c=Q(p+1,7),sig2=sig.map(v=>A(v,c)),m2=D(sig2.reduce(A,Q(0)),Q(sig.length)),v2=S(D(sig2.reduce((a,b)=>A(a,SQ(b)),Q(0)),Q(sig.length)),SQ(m2));
  ck(E(v2,varr),"additive noise retune cannot remove variance heterogeneity");calibrate++;
 }
}
console.log(`PASS recurrence=${recurrence} modeVariance=${modechecks} fourLabel=${four} kurtosis=${mix} retune=${calibrate}`);
