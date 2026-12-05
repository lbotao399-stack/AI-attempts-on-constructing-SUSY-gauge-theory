// Exact conditional literal fundamental clover row aggregation, no source proxy credit.
import fs from 'node:fs';
const S=10n**80n;
const a=(x,y)=>[x[0]+y[0],x[1]+y[1]], n=x=>[-x[1],-x[0]], b=(x,y)=>a(x,n(y)), two=x=>[2n*x[0],2n*x[1]],fd=(x,y)=>x/y-(x%y<0n?1n:0n),cd=(x,y)=>-fd(-x,y);
const m=(x,y)=>{const u=x.flatMap(a=>y.map(b=>a*b));return[u.reduce((s,x)=>s<x?s:x),u.reduce((s,x)=>s>x?s:x)];},ms=(x,y)=>m(x,y).map((a,i)=>i?cd(a,S):fd(a,S));
const interval=x=>{if(x.length!==2||typeof x[0]!=='string'||typeof x[1]!=='string')throw Error('matrix interval');let q=x.map(BigInt);if(q[0]>q[1])throw Error('outward bins reversed');return q;};
const z=()=>[0n,0n];
for(const fn of process.argv.slice(2)){
 const src=fs.readFileSync(fn,'utf8').trim().split('\n').map(JSON.parse);if(src.length!==12)throw Error('not 12 cases: '+fn);
 const rows=Array.from({length:6},z),w=z(),seen=new Set();let om=null,rm=null;
 for(const r of src){
  if(r.S!==String(S)||r.cofactorSolves!==1228||r.orientationOffGridChecks!==21||r.axisMinorContractions!==97||r.ext!=='clock-3-full-Wilson-Haar'||r.vacuumNotFromThisLaw!==true)throw Error('not the literal five-link case');
  const mass=r.mass.toString();if(om===null)om=mass;else if(om!==mass)throw Error('mass mismatch');
  const [i,j,h]=r.case;if(![0,1].includes(i)||![0,1].includes(j)||![-1,0,1].includes(h)||seen.has(r.case.toString()))throw Error('invalid/duplicated angular case');
  seen.add(r.case.toString());const p=interval(r.weight),v=interval(r.reweightMass);if(rm===null)rm=r.reweightMass.toString();if(rm!==r.reweightMass.toString()||v[0]<=0n||p[0]<=0n)throw Error('wrong reweight');
  w[0]+=p[0];w[1]+=p[1];
  if(r.raw.length!==6||r.weighted.length!==6)throw Error('not six literal rows');
  for(let i=0;i<6;i++){const raw=interval(r.raw[i]),wgt=interval(r.weighted[i]),e=ms(raw,ms(p,ms(v,v)));
   if(e[0]!==wgt[0]||e[1]!==wgt[1])throw Error('not the exact declared outward product');
   rows[i]=a(rows[i],wgt);
  }
 }
 if(w[0]>S||w[1]<S)throw Error('literal Gaussian node mass not one');
 const P=two(b(m(rows[1],rows[2]),m(rows[0],rows[3]))),D=n(two(a(m(rows[4],rows[1]),m(rows[5],rows[0]))));
 console.log(JSON.stringify({file:fn,mass:om.split(','),scale:String(S),quadraticScale:String(S*S),rows:rows.map(q=>q.map(String)),P:P.map(String),delta:D.map(String)}));
}

