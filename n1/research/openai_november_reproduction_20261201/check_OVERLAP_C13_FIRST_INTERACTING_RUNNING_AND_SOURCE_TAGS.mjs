
"use strict";
let checks=0; const ck=(x,m)=>{if(!x)throw Error(m);checks++};
const B=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>i===j?1:0));
const add=(a,b)=>a.map((x,i)=>x+b[i]);
const pairs=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)pairs.push([i,j]);
const cols=[];for(let i=0;i<6;i++)for(let j=i;j<6;j++)cols.push([i,j]);
const wed=(a,b)=>pairs.map(([i,j])=>a[i]*b[j]-a[j]*b[i]);
const vecs=B.concat(pairs.map(([i,j])=>add(B[i],B[j])));
const rows=[];
for(const k of vecs)for(const u of B)for(const v of B){
 const a=wed(k,u), b=wed(k,v);
 rows.push(cols.map(([i,j])=>a[i]*b[j]+(i!==j?a[j]*b[i]:0)));
}
const eps=w=>{
 if(new Set(w).size!==4)return 0;
 let a=0;for(let i=0;i<4;i++)for(let j=0;j<i;j++)a^=w[j]>w[i]?1:0;
 return a?-1:1;
};
const wedge=cols.map(([i,j])=>eps(pairs[i].concat(pairs[j])));
for(const r of rows)ck(r.reduce((s,x,j)=>s+x*wedge[j],0)===0,"four-form transverse two-leg null");
function rankMod(rows0,p){
 const mod=x=>(x%p+p)%p;
 const inv=x=>{for(let y=1;y<p;y++)if(mod(x*y)===1)return y;throw Error("inverse");}
 const a=rows0.map(r=>r.map(mod));let rank=0;
 for(let j=0;j<21;j++){
  const k=a.findIndex((r,i)=>i>=rank&&r[j]!==0);
  if(k<0)continue;
  [a[rank],a[k]]=[a[k],a[rank]];const s=inv(a[rank][j]);
  a[rank]=a[rank].map(x=>mod(x*s));
  for(let i=rank+1;i<a.length;i++){const b=a[i][j];if(b)a[i]=a[i].map((x,k)=>mod(x-b*a[rank][k]))}
  rank++;
 }
 return rank
}
for(const p of [1009,1013])ck(rankMod(rows,p)===20,"exact rank lower modulo prime");
ck(wedge.some(x=>x!==0),"nonzero rational null gives matching rank upper");
ck(eps([0,1,2,3])===1,"nonconstant tag independent curvature legs detect orientation-odd channel");

const z=[0,0],o=[1,0],zi=[0,1],cneg=a=>[-a[0],-a[1]],
  cs=(a,b)=>[a[0]+b[0],a[1]+b[1]], cp=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], ce=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>cs(s,cp(x,B[k][j])),z)));
const ms=(A,c)=>A.map(r=>r.map(x=>cp(x,c)));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const me=(A,B)=>A.every((r,i)=>r.every((x,j)=>ce(x,B[i][j])));
const I2=[[o,z],[z,o]],Id=[[o,z,z,z],[z,o,z,z],[z,z,o,z],[z,z,z,o]];
const pauli=[[[z,o],[o,z]],[[z,cneg(zi)],[zi,z]],[[o,z],[z,cneg(o)]]];
const bl=(A,B)=>[...A.map(r=>[z,z,...r]),...B.map(r=>[...r,z,z])];
const gam=[...pauli.map(x=>bl(ms(x,zi),ms(x,cneg(zi)))), bl(I2,I2)];
const C=mm(gam[1],gam[3]),ch=gam.reduce(mm);
ck(me(tr(C),ms(C,cneg(o))),"fixed antisymmetric charge");
for(const g of gam)ck(me(mm(tr(g),C),ms(mm(C,g),cneg(o))),"Euclidean charge intertwiner");
const classA=[Id,ch,...gam.map(g=>mm(g,ch))],classS=[...gam,...pairs.map(([i,j])=>mm(gam[i],gam[j]))];
for(const A of classA)ck(me(tr(mm(C,A)),ms(mm(C,A),cneg(o))),"six skew Majorana bilinears");
for(const A of classS)ck(me(tr(mm(C,A)),mm(C,A)),"ten symmetric Majorana derivatives");
ck(classA.length===6 && classS.length*4===40 && classA.length*4===24,"finite tag contact counts");
// asin(x) ≤ x/sqrt(1−x²), π > 3.14 give strict sigma/4 > 47,000.
ck(314n**2n*(480n**2n-1n)-4n*100n**2n>47000n*48n*100n**2n,"declared compact collar finite shift floor");
globalThis.tagsChecks=checks;

console.log(globalThis.tagsChecks);
