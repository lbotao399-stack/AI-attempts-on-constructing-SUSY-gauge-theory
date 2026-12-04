"use strict";
const ck=(x,m)=>{if(!x)throw Error(m)};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a};
const Q=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}let g=gcd(n,d);ck(d!==0n,"den");return[n/g,d/g]}, A=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), N=a=>[-a[0],a[1]], S=(a,b)=>A(a,N(b)), M=(a,b)=>Q(a[0]*b[0],a[1]*b[1]), E=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const I=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j))),R=[[-1,2,2,0],[2,-1,2,0],[2,2,-1,0],[0,0,0,3]],J=I.map(r=>r.map(x=>3*x));
const plus=(x,e)=>x.map((v,j)=>j===e[0]?v+e[1]:v),word=x=>x.flatMap((v,j)=>Array.from({length:Math.abs(v)},()=>[j,Math.sign(v)])),perm=a=>a.length?a.flatMap((x,i)=>perm(a.slice(0,i).concat(a.slice(i+1))).map(p=>[x,...p])):[[]],keys=(i,j)=>[Math.min(i,j),Math.max(i,j)].join(","),zmap=()=>new Map(),get=(m,k)=>m.get(k)||Q(0),add=(m,k,v)=>m.set(k,A(get(m,k),v));
function paths(d){let w=word(d);return [...new Map(perm(w.map((_,i)=>i)).map(p=>{let r=p.map(i=>w[i]);return[JSON.stringify(r),r]})).values()]}
function quad(P,d){let C=Array.from({length:4},zmap);for(let w of P){let x=[0,0,0,0];for(let e of w){let y=plus(x,e),r=e[1]>0?x:y,mu=e[0],c=r.map((v,j)=>2*v+(j===mu?1:0)-d[j]);for(let i=0;i<4;i++)for(let j=i;j<4;j++)add(C[mu],keys(i,j),Q(-e[1]*c[i]*c[j]*(i===j?1:2),8*P.length));x=y}}return C}
const derivative=(m,j)=>{let out=Array.from({length:4},()=>Q(0));for(let[k,v]of m){let[i,l]=k.split(",").map(Number);if(i===j)out[l]=A(out[l],v);if(l===j)out[i]=A(out[i],v)}return out};
function testzero(m){return [...m.values()].every(v=>E(v,Q(0)))}
let sym=0,syzygy=0,loops=0,gauge=0,cancel=0;
for(let B of [R,J])for(let row of B){
 let actual=quad(paths(row),row),D=Array.from({length:4},zmap);
 for(let mu=0;mu<4;mu++){for(let i=0;i<4;i++)for(let j=i;j<4;j++){let c=(i===mu&&j===mu?1:0)-row[i]*row[j]*(i===j?1:2);add(D[mu],keys(i,j),S(Q(row[mu]*c,24),get(actual[mu],keys(i,j))))}}
 let dot=zmap();for(let mu=0;mu<4;mu++)for(let[k,v]of D[mu]){let w=k.split(",").map(Number).concat([mu]).sort((a,b)=>a-b).join(",");add(dot,w,v)}ck(testzero(dot),"quadratic discrepancy transverse");sym++;
 for(let mu=0;mu<4;mu++){let out=zmap();for(let nu=0;nu<4;nu++){let u=derivative(D[mu],nu),v=derivative(D[nu],mu);for(let rho=0;rho<4;rho++)add(out,keys(nu,rho),M(Q(1,3),S(u[rho],v[rho])))}
  ck([...new Set([...out.keys(),...D[mu].keys()])].every(k=>E(get(out,k),get(D[mu],k))),"Koszul derivative syzygy");syzygy++;
 }
 let base=word(row);
 for(let mu=0;mu<4;mu++)for(let nu=0;nu<4;nu++)if(mu!==nu)for(let rho=0;rho<4;rho++){
  let pl=[[nu,1],[mu,1],[nu,-1],[mu,-1]],P1=pl.concat(base),P2=[[rho,1],...pl,[rho,-1],...base],q1=quad([P1],row),q2=quad([P2],row);
  for(let a=0;a<4;a++)for(let i=0;i<4;i++)for(let j=i;j<4;j++){let k=keys(i,j),tar=(a===mu&&k===keys(rho,nu)?-1:0)+(a===nu&&k===keys(rho,mu)?1:0);ck(E(S(get(q2[a],k),get(q1[a],k)),Q(tar)),"translated plaquette quadratic current")}
  loops++;
 }
}
let seed=7n;const rng=n=>{seed=(1664525n*seed+1013904223n)%4294967296n;return BigInt(seed%BigInt(n))},v=()=>rng(13)-6n;
for(let t=0;t<800;t++){
 let s=Array.from({length:4},v),u=Array(4).fill(0n);for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){let a=v();u[i]+=a*s[j];u[j]-=a*s[i]}
 ck(s.reduce((a,b,i)=>a+b*u[i],0n)===0n,"test transverse");
 let S0=s.reduce((a,b)=>a+b*b,0n),T=s.reduce((a,b)=>a+b**4n,0n),U=u.reduce((a,b)=>a+b*b,0n),V=s.reduce((a,b,i)=>a+b*b*u[i]*u[i],0n),base=0n,extra=0n;
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){let q=(s[i]*u[j]-s[j]*u[i])**2n;base+=q;extra+=(s[i]*s[i]+s[j]*s[j])*q}
 ck(base===S0*U&&extra===T*U+S0*V&&extra>=0n&&extra<=S0*S0*U,"positive improved Hessian exact and relative bound");gauge++;
 let numCoeff=Q(0);for(let i=0;i<4;i++)numCoeff=A(numCoeff,M(Q(2n*u[i]),Q(s[i]*s[i]*u[i],24)));ck(E(S(numCoeff,Q(V,12)),Q(0)),"inverse/numerator correction cancellation");cancel++;
}
console.log(`PASS transverse=${sym} syzygy=${syzygy} loopCorrection=${loops} improvedHessian=${gauge} covarianceCancellation=${cancel}`);
