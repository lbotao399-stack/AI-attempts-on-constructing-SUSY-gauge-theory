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
const clocks=[0,1,2,14,15,16,17,18], zz=[[0,0,0],[1,0,0],[2,0,0],[1,1,0],[2,1,0],[1,1,1]], out={};
for(const d of clocks)for(const z of zz)out[d+":"+z]=[Z,Z,Z,Z,Z];
for(let i=0;i<C.length;i++)for(let j=0;j<C.length;j++)for(let k=0;k<C.length;k++){
  const B=su(id(I(7),2),ad(ad(C[i],C[j]),C[k])), s=ad(ad(S[i],S[j]),S[k]);
  const D=rt(mu(ad(sq(su(B,O)),s),ad(sq(ad(B,O)),s)));
  const rho=dv(sc(B,2),ad(ad(ad(sq(B),O),s),D));
  if(rho[0]<=0n||rho[1]>=Q)throw Error("rho range");
  const rp=[O];for(let l=0;l<N;l++)rp.push(mu(rp[l],rho));
  const inv=dv(O,mu(D,ad(O,rp[N])));
  const g=l=>{l=Math.abs(l);return mu(su(rp[l],rp[N-l]),inv);};
  const w=mult[i]*mult[j]*mult[k], a=[i,j,k];
  const cs=a.map(t=>[O,C[t],su(sc(sq(C[t]),2),O)]);
  const ds=a.map(t=>[Z,S[t],sc(mu(S[t],C[t]),2)]);
  const zC=zz.map(z=>z.reduce((p,x,l)=>mu(p,cs[l][x]),O));
  const zS=zz.map(z=>z.map((x,r)=>z.reduce((p,y,l)=>mu(p,l===r?ds[l][y]:cs[l][y]),O)));
  for(const d of clocks){
    const gm=g(d-1),gc=g(d),gp=g(d+1);
    const scalar=su(mu(B,gc),id(ad(gm,gp),2)), temporal=id(su(gm,gp),2);
    for(let r=0;r<zz.length;r++){
      const a=out[d+":"+zz[r]];
      a[0]=ad(a[0],sc(mu(scalar,zC[r]),w));a[1]=ad(a[1],sc(mu(temporal,zC[r]),w));
      for(let l=0;l<3;l++)a[2+l]=ad(a[2+l],sc(mu(gc,zS[r][l]),w));
    }
  }
}
for(const key of Object.keys(out))out[key]=out[key].map(a=>id(a,N**3));
for(const a of Object.values(out).flat())if((a[1]-a[0])*10n**22n>=Q)throw Error("interval width");
const ref=su(out["0:1,0,0"][0],out["0:1,0,0"][2]);
if(ref[0]*10n**14n< -3168690559454n*Q || ref[1]*10n**14n> -3168690559451n*Q)throw Error("independent local check");
function one(u,v){
  const d=Math.abs(u[0]-v[0]), z=u.slice(1).map((x,i)=>Math.abs(x-v[1+i])).sort((a,b)=>b-a);
  const [a,...w]=out[d+":"+z];
  return ad(abs(a),rt(w.reduce((s,t)=>ad(s,sq(t)),Z)));
}
const max=(bounds)=>bounds.reduce(([a,b],[c,d])=>[a>c?a:c,b>d?b:d],Z);
const sum=(bounds)=>bounds.reduce(ad,Z);
const block=(U,V)=>{
  const r=max(U.map(u=>sum(V.map(v=>one(u,v))))),c=max(V.map(v=>sum(U.map(u=>one(u,v)))));
  const schur=rt(mu(r,c));
  const frobenius=rt(sum(U.flatMap(u=>V.map(v=>sq(one(u,v))))));
  return schur[1]<frobenius[1]?schur:frobenius;
};
const ends=t=>[[t,0,0,0],[t,1,0,0]];
function pins(t){return [0,1].flatMap(i=>[[t,i,0,0],[t,i,-1,0],[t,i,1,0],[t,i,0,-1],[t,i,0,1]]);}
const reflected=process.argv.includes('--reflected');
const A=[0,1,2].flatMap(ends),B=(reflected?[16,17]:[17,18]).flatMap(ends),X=pins(1);
const bounds={g:block(A,B),lA:block(X,A),cB:block(X,B)};
for(const t of [16,17,18]){
  const Y=t===(reflected?18:16)?ends(t):pins(t);
  bounds["lB"+t]=block(B,Y);bounds["cA"+t]=block(A,Y);bounds["s"+t]=block(X,Y);
}
const caps=reflected?{g:[777,10**9],lA:[460,1000],cB:[660,10**9],
  lB16:[441,1000],cA16:[1480,10**9],s16:[1273,10**9],
  lB17:[441,1000],cA17:[672,10**9],s17:[582,10**9],
  lB18:[107,1000],cA18:[146,10**9],s18:[126,10**9]}:{g:[352,10**9],lA:[460,1000],cB:[301,10**9],
  lB16:[107,1000],cA16:[711,10**9],s16:[602,10**9],
  lB17:[441,1000],cA17:[711,10**9],s17:[602,10**9],
  lB18:[441,1000],cA18:[363,10**9],s18:[279,10**9]};
const up=Object.fromEntries(Object.entries(caps).map(([k,[a,b]])=>[k,id(I(a),b)]));
for(const [k,a] of Object.entries(bounds)){
  const [b,d]=caps[k]; if(a[1]*BigInt(d)>=BigInt(b)*Q)throw Error("guard "+k);
}
const x=id(I(383),100),y=id(I(2761),1000),g=up.g,U=ad(up.cB,mu(mu(g,x),up.lA));
const tau=mu(mu(x,y),sq(g));if(tau[1]*10n**15n>=(reflected?6385n:1311n)*Q)throw Error("tau guard");
for(const t of [16,17,18]){
  const lB=up["lB"+t],cA=up["cA"+t],s=up["s"+t],V=ad(cA,mu(mu(lB,y),g));
  const M=ad(ad(s,mu(mu(cA,x),up.lA)),mu(mu(lB,y),U)), J=mu(mu(mu(mu(V,x),g),y),U);
  // Round tails above their Taylor bounds, for either guarded tau:
  // (1-tau)^(-8)-1-8tau <= 36.01 tau^2, (1-tau)^(-9)-1 <=9.01 tau.
  // Use exact rational products at higher scale for the sub-ulp(<1e-28) tail.
  const m=M[1],j=J[1],u=tau[1];
  const hi=3601n*m*u*u+901n*j*u*Q;
  if(hi*10n**28n>=(reflected?({16:12000n,17:7800n,18:1810n}[t]):250n)*100n*Q**3n)throw Error("five-bridge guard");
  console.log("higher",t,Number(hi)/Number(100n*Q**3n),"per unit isolated p_A p_B");
}
console.log("240 coefficients; directed widths <1e-22; expanded centered AP support and bridge guards passed");
if(process.argv.includes("--table"))console.log(JSON.stringify(Object.fromEntries(Object.entries(out).map(([k,v])=>[k,v.map(a=>a.map(String))]))));
