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
const clocks=[0,1,2,15,16,17], zz=["0","e1","e1+e2"], out={};
for(const d of clocks)for(const z of zz)out[d+":"+z]=[Z,Z,Z];
for(let i=0;i<C.length;i++)for(let j=0;j<C.length;j++)for(let k=0;k<C.length;k++){
  const B=su(id(I(7),2),ad(ad(C[i],C[j]),C[k])), s=ad(ad(S[i],S[j]),S[k]);
  const D=rt(mu(ad(sq(su(B,O)),s),ad(sq(ad(B,O)),s)));
  const rho=dv(sc(B,2),ad(ad(ad(sq(B),O),s),D));
  if(rho[0]<=0n||rho[1]>=Q)throw Error("rho range");
  const rp=[O];for(let l=0;l<N;l++)rp.push(mu(rp[l],rho));
  const inv=dv(O,mu(D,ad(O,rp[N])));
  const g=l=>{l=Math.abs(l);return mu(su(rp[l],rp[N-l]),inv);};
  const w=mult[i]*mult[j]*mult[k],
    zC=[O,C[i],mu(C[i],C[j])],zS=[Z,S[i],mu(S[i],C[j])];
  for(const d of clocks){
    const gm=g(d-1),gc=g(d),gp=g(d+1);
    const scalar=su(mu(B,gc),id(ad(gm,gp),2)), temporal=id(su(gm,gp),2);
    for(let r=0;r<zz.length;r++){
      const a=out[d+":"+zz[r]];
      a[0]=ad(a[0],sc(mu(scalar,zC[r]),w));a[1]=ad(a[1],sc(mu(temporal,zC[r]),w));
      a[2]=ad(a[2],sc(mu(gc,zS[r]),w));
    }
  }
}
for(const key of Object.keys(out))out[key]=out[key].map(a=>id(a,N**3));
for(const a of Object.values(out).flat())if((a[1]-a[0])*10n**22n>=Q)throw Error("interval width");
const d=su(out["0:e1"][0],out["0:e1"][2]);
if(d[0]*10n**14n< -3168690559454n*Q || d[1]*10n**14n> -3168690559451n*Q)throw Error("independent local check");
console.log("54 coefficients; directed widths <1e-22; source and reader blocks at six AP clocks");
for(const key of ["0:e1","15:0","16:e1","17:e1+e2"])console.log(key,...out[key].map(a=>a.map(v=>Number(v)/Number(Q))));

// Auxiliary sharp uniform matrix bounds used in the open-bridge estimates.
function oneNorm(d,z){
  const [a,b,c]=out[d+":"+z];
  return ad(abs(a),rt(ad(sq(b),sc(sq(c),z==="e1+e2"?2:1))));
}
const nrm=(L)=>rt(L.reduce((a,b)=>ad(a,sq(b)),Z));
const caps={
  g:[nrm([15,16,17].map(d=>ad(oneNorm(d,"0"),oneNorm(d,"e1")))),320,1000000000],
  lA:[nrm([0,1,1].flatMap(d=>[oneNorm(d,"0"),oneNorm(d,"e1")])),279,1000],
  lB:[nrm([oneNorm(0,"e1"),oneNorm(0,"e1+e2")]),73,1000],
  cB:[nrm([oneNorm(16,"0"),oneNorm(16,"e1")]),917,10000000000],
  cA:[nrm([15,16,17].flatMap(d=>[oneNorm(d,"e1"),oneNorm(d,"e1+e2")])),209,1000000000],
  s:[oneNorm(16,"e1"),623,10000000000]
};
for(const [name,[a,b,d]] of Object.entries(caps))
  if(a[1]*BigInt(d)>=BigInt(b)*Q)throw Error("cap "+name);
console.log("All six directed complete-support AP norm guards passed");
if(process.argv.includes("--table"))console.log(JSON.stringify(Object.fromEntries(Object.entries(out).map(([k,v])=>[k,v.map(a=>a.map(String))]))));
