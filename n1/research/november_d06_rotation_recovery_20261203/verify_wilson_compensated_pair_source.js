const assert=(b,m='check')=>{if(!b)throw Error(m)};
const plus=(a,b)=>a.map((x,i)=>x+b[i]),neg=a=>a.map(x=>-x),key=a=>a.join(','),e=i=>Array.from({length:4},(_,j)=>j===Math.abs(i)-1?Math.sign(i):0),zero=[0,0,0,0];
const W=[],D=[];for(let s of [-4,-3,-2,-1,1,2,3,4])for(let t of [-4,-3,-2,-1,1,2,3,4])if(Math.abs(s)!==Math.abs(t)){if(s>0&&t>s)W.push([s,t,-s,-t]);for(let r of [s,-s,t,-t])D.push([r,s,t,-s,-t,-r,t,s,-t,-s]);}
assert(W.length===6&&D.length===192);let labels=0,entries=0,pairs=0,shared=0;
function occ(w){let x=zero,o=[];for(let s of w){let y=plus(x,e(s));o.push([s>0?x:y,Math.abs(s),Math.sign(s)]);x=y;}assert(x.every(v=>v===0),'closed');labels++;return o}
function hessian(pair,ww){let sums=[[0,0],[0,0]],both=0,pos=0,minus=0;for(let w of ww){let os=occ(w),shifts=new Map();for(let [x,a] of os)for(let [y,b] of pair)if(a===b){let d=plus(y,neg(x));shifts.set(key(d),d)}for(let d of shifts.values()){let ms=pair.map(([y,b])=>os.filter(([x,a])=>a===b&&key(plus(x,d))===key(y)).reduce((s,[x,a,sgn])=>s+sgn,0));entries++;if(ms[0]&&ms[1]){both++;if(ms[0]===1&&ms[1]===1)pos++;if(ms[0]===-1&&ms[1]===-1)minus++;}for(let i=0;i<2;i++)for(let j=0;j<2;j++)sums[i][j]+=ms[i]*ms[j]}}return{sums,both,pos,minus}}
for(let a=1;a<=4;a++)for(let b=1;b<=4;b++)if(a!==b){let pair=[[zero,a],[plus(e(b),e(b)),a]],w=hessian(pair,W),d=hessian(pair,D);assert(JSON.stringify(w.sums)==='[[6,0],[0,6]]'&&w.both===0);assert(JSON.stringify(d.sums)==='[[480,16],[16,480]]'&&d.both===16&&d.pos===8&&d.minus===8);pairs++;shared+=d.both;}
let gauss=0,orth=0;
for(let k=0n;k<=80n;k++){let a=72000n+30n*k,b=k,s=a*a+b*b,o=-2n*a*b,det=a*a-b*b;
assert(det>0n&&3n*12000n**2n*13n>s);assert(3n*(s*s-o*o)===3n*det*det);gauss++;
let qz=3n*o*s-3n*s*o,cz=3n*s*s-3n*o*o;assert(qz===0n&&cz>0n);
for(let j=-24n;j<=24n;j++){assert(6n*(5n-j)*qz+cz===cz);orth++;}
}
console.log(`PASS pairs=${pairs} labels=${labels} translatedEntries=${entries} shared=${shared} Gaussian=${gauss} compensation=${orth}`);
