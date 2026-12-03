#!/usr/bin/env node
// N48, m=-1/2. Directed integer intervals, output in units 2^-96.
const N=48,Q=1n<<96n,O=[Q,Q],Z=[0n,0n],I=n=>[BigInt(n)*Q,BigInt(n)*Q];
const flo=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),cei=(a,b)=>-flo(-a,b);
const ad=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]], su=(a,b)=>ad(a,neg(b));
function mu(a,b){
  if(a[0]>=0n&&b[0]>=0n)return [a[0]*b[0]/Q,cei(a[1]*b[1],Q)];
  const s=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];
  return [flo(s.reduce((a,b)=>a<b?a:b),Q),cei(s.reduce((a,b)=>a>b?a:b),Q)];
}
const abs=a=>a[0]>=0n?a:a[1]<=0n?neg(a):[0n,(-a[0]>a[1]?-a[0]:a[1])];
const sq=a=>mu(abs(a),abs(a));
const sc=(a,n)=>n>=0?[a[0]*BigInt(n),a[1]*BigInt(n)]:sc(neg(a),-n);
const id=(a,n)=>[flo(a[0],BigInt(n)),cei(a[1],BigInt(n))];
const dv=(a,b)=>{if(b[0]<=0n)throw Error("nonpositive divisor");return mu(a,[flo(Q*Q,b[1]),cei(Q*Q,b[0])]);};
function isqrt(x){
  if(x<0n)throw Error("negative square root");
  if(x<=1n)return x;
  let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));
  for(;;){const b=(a+x/a)/2n;if(b>=a)return a;a=b;}
}
const rt=a=>[isqrt(a[0]*Q),isqrt(a[1]*Q)+1n];
// Consecutive decimal endpoints bracketing pi.
const P=314159265358979323846264338327950288419716939937510582097494459230781640628620n;
const den=10n**77n, pi=[flo(P*Q,den),cei((P+1n)*Q,den)];
if(pi[0]<3n*Q||pi[1]>=4n*Q)throw Error("pi range");
const C=[],S=[], mult=[];
for(let k=0;k<=N/2;k++){
  const x=id(sc(pi,2*k),N), xx=sq(x);
  let s=x,c=O,ts=x,tc=O;
  for(let j=1;j<=28;j++){
    ts=id(mu(ts,xx),(2*j)*(2*j+1));tc=id(mu(tc,xx),(2*j-1)*(2*j));
    s=ad(s,j%2?neg(ts):ts);c=ad(c,j%2?neg(tc):tc);
  }
  // Next-term remainders < 1e-40 uniformly for |x|<=pi<22/7, below one fixed-point ulp.
  C.push([c[0]-1n,c[1]+1n]);S.push(sq([s[0]-1n,s[1]+1n]));mult.push(k===0||k===N/2?1:2);
}
const clocks=[0,1,2,14,15,16,17,18],zz=["0","e1","2e1","e1+e2","2e1+e2","e1+e2+e3"],out={};
for(const d of clocks)for(const z of zz)out[d+":"+z]=[Z,Z,Z,Z];
const c2=C.map(c=>su(sc(sq(c),2),O)),s2=S.map((x,i)=>sc(mu(x,C[i]),2));
for(let i=0;i<C.length;i++)for(let j=0;j<C.length;j++)for(let k=0;k<C.length;k++){
  const B=su(id(I(7),2),ad(ad(C[i],C[j]),C[k])), s=ad(ad(S[i],S[j]),S[k]);
  const D=rt(mu(ad(sq(su(B,O)),s),ad(sq(ad(B,O)),s)));
  const rho=dv(sc(B,2),ad(ad(ad(sq(B),O),s),D));
  if(rho[0]<=0n||rho[1]>=Q)throw Error("rho range");
  const rp=[O];for(let l=0;l<N;l++)rp.push(mu(rp[l],rho));
  const inv=dv(O,mu(D,ad(O,rp[N])));
  const g=l=>{l=Math.abs(l);return mu(su(rp[l],rp[N-l]),inv);};
  const w=mult[i]*mult[j]*mult[k],
    zC=[O,C[i],c2[i],mu(C[i],C[j]),mu(c2[i],C[j]),mu(mu(C[i],C[j]),C[k])],
    zS=[Z,S[i],s2[i],mu(S[i],C[j]),mu(s2[i],C[j]),mu(mu(S[i],C[j]),C[k])];
  for(const d of clocks){
    const gm=g(d-1),gc=g(d),gp=g(d+1);
    const scalar=su(mu(B,gc),id(ad(gm,gp),2)), temporal=id(su(gm,gp),2);
    for(let r=0;r<zz.length;r++){
      const a=out[d+":"+zz[r]];
      a[0]=ad(a[0],sc(mu(scalar,zC[r]),w));a[1]=ad(a[1],sc(mu(temporal,zC[r]),w));
      a[2]=ad(a[2],sc(mu(gc,zS[r]),w)); if(r===4)a[3]=ad(a[3],sc(mu(gc,mu(S[j],c2[i])),w));
    }
  }
}
for(const key of Object.keys(out))out[key]=out[key].map(a=>id(a,N**3));
for(const a of Object.values(out).flat())if((a[1]-a[0])*10n**22n>=Q)throw Error("interval width");
const d=su(out["0:e1"][0],out["0:e1"][2]);
if(d[0]*10n**14n< -3168690559454n*Q || d[1]*10n**14n> -3168690559451n*Q)throw Error("independent local check");
console.log("192 selected interval coordinates; symmetric/zero entries kept");
for(const key of ["0:e1","14:2e1+e2","16:e1+e2+e3","18:e1+e2"])console.log(key,...out[key].map(a=>a.map(v=>Number(v)/Number(Q))));

const cls={"000":["0",0],"100":["e1",1],"200":["2e1",1],"110":["e1+e2",2],"210":["2e1+e2",1],"111":["e1+e2+e3",3]};
function guard(a,b){
 const table=a.map(x=>b.map(y=>{
   const z=x.slice(1).map((q,j)=>Math.abs(q-y[j+1])).sort((a,b)=>b-a).join("");
   const [key,mult]=cls[z], [s,t,r,v]=out[Math.abs(x[0]-y[0])+":"+key];
   return ad(abs(s),rt(ad(sq(t),ad(sc(sq(r),mult),sq(v)))));
 }));
 const maxr=table.map(row=>row.reduce(ad,Z)).map(x=>x[1]).reduce((a,b)=>a>b?a:b);
 const maxc=b.map((_,j)=>table.reduce((v,row)=>ad(v,row[j]),Z)).map(x=>x[1]).reduce((a,b)=>a>b?a:b);
 const p=rt(mu([maxr,maxr],[maxc,maxc]))[1],q=rt(table.flat().map(sq).reduce(ad,Z))[1];
 return p<q?p:q;
}
const ends=t=>[[t,0,0,0],[t,1,0,0]];
const pins=t=>[...ends(t),...[0,1].flatMap(x=>[[t,x,1,0],[t,x,-1,0],[t,x,0,1],[t,x,0,-1]])];
const AA=[0,1,2].flatMap(ends),BB=[17,18].flatMap(ends),SS=pins(1);
const rs=[ends(16),ends(17),pins(17),ends(18),pins(18)];
const check=(a,n,d)=>{if(a*BigInt(d)>=Q*BigInt(n))throw Error("guard "+n+"/"+d+" got "+Number(a)/Number(Q));};
check(guard(AA,BB),352,10**9);
check(guard(AA,SS),460,10**3);
check(guard(BB,SS),301,10**9);
for(const r of rs){
  check(guard(r,AA),711,10**9);
  check(guard(r,BB),441,10**3);
  check(guard(r,SS),602,10**9);
}
console.log("18 complete-support block guards; all passed");

const B6=[16,17,18].flatMap(ends),rs6=[pins(17),ends(16),ends(18),pins(16),pins(18)];
check(guard(AA,B6),790,10**9);
check(guard(B6,SS),672,10**9);
const scaps=[
 [672,460,582],
 [709,374,601],
 [146,374,126],
 [1482,443,1274],
 [307,443,267],
];
const tail_caps=[72,64,45,98,57];
const F=(n,d=1n)=>[BigInt(n),BigInt(d)], fa=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]],
 fs=(x,y)=>fa(x,[-y[0],y[1]]), fm=(x,y)=>[x[0]*y[0],x[1]*y[1]], fd=(x,y)=>[x[0]*y[1],x[1]*y[0]];
const prodSix=(...v)=>v.reduce(fm,F(1)), U=(...v)=>v.reduce(fa,F(0)), 
 x6=F(383,100),g6=F(790,1e9),as6=F(460,1e3),bs6=F(672,1e9),tau6=prodSix(x6,x6,g6,g6);
function lt(x,y){return x[0]*y[1]<y[0]*x[1];}
const print=x=>Number(x[0])/Number(x[1]);
for(let j=0;j<rs6.length;j++){
 const [ka,kb,kd]=scaps[j],R=rs6[j];check(guard(R,AA),ka,1e9);check(guard(R,B6),kb,1e3);check(guard(R,SS),kd,1e9);
 const ca=F(ka,1e9), rb=F(kb,1e3), dd=F(kd,1e9), u=U(bs6,prodSix(g6,x6,as6)),v=U(ca,prodSix(rb,x6,g6));
 const m=U(dd,prodSix(ca,x6,as6),prodSix(rb,x6,u)),b=prodSix(v,x6,g6,x6,u);
 const raw=prodSix(F(2),F(954,1000),F(1,48**3),
    U(fd(prodSix(m,F(78),tau6,tau6),fs(F(1),prodSix(F(5),tau6))),fd(prodSix(b,F(13),tau6),fs(F(1),prodSix(F(7),tau6)))));
 if(!lt(raw,F(tail_caps[j],10n**32n))) throw Error("six-link tail "+j+" "+print(raw));
 console.log("six-link spin remainder cap 1e-32 units",tail_caps[j]);
}
if(!lt(fd(prodSix(F(12),tau6),fs(F(1),tau6)),F(11,10n**11n)))throw Error("six-link vacuum log cap");
if(process.argv.includes("--table"))console.log(JSON.stringify(Object.fromEntries(Object.entries(out).map(([k,v])=>[k,v.map(a=>a.map(String))]))));
