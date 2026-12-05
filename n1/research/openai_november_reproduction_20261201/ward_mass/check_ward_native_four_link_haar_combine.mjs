// Exact aggregation of twelve independently replayed native conditional moment packets.
function combine(records){
 const S=10n**120n, bx=(q)=>{if(!Array.isArray(q)||q.length!==2||q.some(x=>typeof x!=="string"||!/^(-?\d+)$/.test(x)))throw Error("bad interval");const r=q.map(BigInt);if(r[0]>r[1])throw Error("reversed interval");return r;};
 const z=()=>[0n,0n], A=(x,y)=>[x[0]+y[0],x[1]+y[1]], N=x=>[-x[1],-x[0]],Q=(x,n)=>x.map(v=>v*n);
 function M(x,y){let L=x.flatMap(a=>y.map(b=>a*b)).sort((a,b)=>a<b?-1:a>b?1:0);return[L[0],L.at(-1)];}
 const encl=(x,y)=>x[0]<=y[0]&&x[1]>=y[1];
 const seen=new Set(), mean=Array.from({length:7},z);let wt=z(), checks=0;
 for(const r of records){
 const [i,j,t]=r.case;
 if(![0,1].includes(i)||![0,1].includes(j)||![-1,0,1].includes(t)||r.S!==String(S)||r.cofactorSolves!==1228||r.orientationOffGridChecks!==21)throw Error("bad case record");
 const h=r.case.join(",");if(seen.has(h))throw Error("duplicate "+h);seen.add(h);checks++;
 const w=bx(r.weight);if(w[0]<=0n)throw Error("bad quadrature weight");wt=A(wt,w);checks++;
 if(r.raw.length!==7||r.weighted.length!==7)throw Error("not complete rows");
 for(let j=0;j<7;j++){const x=bx(r.raw[j]),v=bx(r.weighted[j]);if(!encl(Q(v,S),M(w,x)))throw Error("weighted row not enclosing product");mean[j]=A(mean[j],v);checks++;}
 }
 if(seen.size!==12||!encl(wt,[S,S]))throw Error("missing case or quadrature weights not normalized");
 checks+=2;
 const P=Q(A(M(mean[1],mean[2]),N(M(mean[0],mean[3]))),2n),D=Q(N(A(M(mean[4],mean[1]),M(mean[5],mean[0]))),2n);
 if(mean[6][0]<=0n)throw Error("no certified physical vacuum");
 const printed=(q,den)=>q.map(x=>Number(x)/Number(den));
 return {cases:seen.size,checks,exactScaledRows:mean.map(q=>q.map(String)),exactScaledP:P.map(String),exactScaledDelta:D.map(String),printedRows:mean.map(m=>printed(m,S)),printedP:printed(P,S*S),printedDelta:printed(D,S*S),weight:printed(wt,S)};
}
import {readFileSync} from 'node:fs';
const rec=process.argv.slice(2).flatMap(path=>{const v=readFileSync(path,'utf8').trim();try{return JSON.parse(v);}catch{return v.split(/\n/g).filter(Boolean).map(r=>JSON.parse(r));}});
const ans=combine(rec);

for(const t of [-1,0,1]){
 const a=rec.find(r=>r.case.join()===[0,1,t].join()),b=rec.find(r=>r.case.join()===[1,0,t].join());
 if(!a||!b)throw Error("missing radial-interchange control");
 for(let j=0;j<7;j++){if(BigInt(a.raw[j][0])>BigInt(b.raw[j][1])||BigInt(a.raw[j][1])<BigInt(b.raw[j][0]))throw Error("nonoverlapping radius-swap bins");ans.checks++;}
}
const within=(r,l,h,exp,scale)=>{const den=10n**BigInt(exp);if(BigInt(r[0])*den<=BigInt(l)*scale||BigInt(r[1])*den>=BigInt(h)*scale)throw Error("native combined bins failed");ans.checks++;};
within(ans.exactScaledRows[6],966661,966662,6,10n**120n);
within(ans.exactScaledP,-926884,-926883,56,10n**240n);
within(ans.exactScaledDelta,963893,963894,56,10n**240n);
console.log(JSON.stringify(ans,null,2));
