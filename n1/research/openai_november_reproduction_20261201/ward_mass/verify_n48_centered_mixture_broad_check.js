#!/usr/bin/env node
// Exact interval assembly for the two N48 centered conditional row sets.
// Internally raw rows use units 1e-29, and a separate 10^18 integer scale.
const Q=10n**18n;
function decimal(s){
  const neg=s[0]==="-"; if(neg)s=s.slice(1);
  const [a,b=""]=s.split(".");
  if (b.length>18)throw Error("scale");
  return (neg?-1n:1n)*BigInt((a||"0")+b.padEnd(18,"0"));
}
const flo=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),cei=(a,b)=>-flo(-a,b);
const neg=([a,b])=>[-b,-a], sum=([a,b],[c,d])=>[a+c,b+d], dif=(a,b)=>sum(a,neg(b));
const rat=([a,b],n,d)=>n<0n?rat(neg([a,b]),-n,d):[flo(n*a,d),cei(n*b,d)];
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const mul=([a,b],[c,d])=>{const T=[a*c,a*d,b*c,b*d];return [flo(T.reduce(min),Q),cei(T.reduce(max),Q)];};
const f=[".171571746",".141526082","7.05652890",".328892475","-1.45311960","-.0516818913","-1.60867179","-.0354246893"];
const r=["-17.7230096","-.513784718","12.8331713",".611707683","-2.60295347","-.0945111434","1.17848514","1.52641838"];
// Order: G17±, E16±, E18±, noncentral full sink G_td±.
// Uncontracted higher-bridge caps in the raw 1e-29 scale before pin/Pf/volume factors.
const ft=Array(8).fill(25n), rt=[780n,780n,1200n,1200n,181n,181n,1200n,1200n];
// Rounded cubic centers plus conservative allowed absolute replay radii, same raw units.
const perShapeF=".010", perShapeR=".100";
function spin(mid,tails,cap,ref){
 const g=mid.map((s,i)=>{const a=decimal(s),e=decimal(cap)+cei(tails[i]*15n*Q,48n**3n);return [a-e,a+e]});
 let b=[0,1].map(i=>rat(ref?dif(g[2+i],g[6+i]):dif(g[6+i],g[4+i]),1n,2n));
 let t=[0,1].map(i=>rat(dif(g[4+i],g[2+i]),1n,2n));
 return [...b,...t,g[0],g[1]];
}
const F=spin(f,ft,perShapeF,false), R=spin(r,rt,perShapeR,true);
const W=F.map((p,i)=>sum(rat(p,1853n,2000n),rat(R[i],147n,2000n)));
function signs([b,c,t,u,g,h]){
 return [rat(dif(mul(b,u),mul(c,t)),2n,1n),rat(sum(mul(g,u),mul(h,t)),-2n,1n)];
}
function check(a,lo,hi){
 if(a[0]<decimal(lo)||a[1]>decimal(hi))throw Error("interval sign guard");
 return a.map(q=>Number(q)/Number(Q));
}
const [P,D]=signs(W);
console.log("P, delta (raw units 1e-58)",check(P,"-.704","-.061"),check(D,".052",".707"));
