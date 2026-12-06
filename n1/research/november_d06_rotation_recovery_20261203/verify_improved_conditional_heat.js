const assert=(b,m='check')=>{if(!b)throw Error(m)};
const plus=(a,b)=>a.map((x,i)=>x+b[i]),key=a=>a.join(','),e=i=>Array.from({length:4},(_,j)=>j===Math.abs(i)-1?Math.sign(i):0);
let labels=0,entries=0;
for(let target=1;target<=4;target++){
 let counts={},net={},sq=0,signedsq=0,inc=0,N=0;
 for(let s of [-4,-3,-2,-1,1,2,3,4])for(let t of [-4,-3,-2,-1,1,2,3,4])if(Math.abs(s)!==Math.abs(t))for(let r of [s,-s,t,-t]){
  let p=[r,s,t,-s,-t,-r,t,s,-t,-s],x=[0,0,0,0],hits=new Map();N++;
  for(let l of p){let y=plus(x,e(l)),b=l>0?x:y;if(Math.abs(l)===target){let z=hits.get(key(b))||[0,0];z[0]++;z[1]+=Math.sign(l);hits.set(key(b),z);}x=y;}
  assert(!x.some(Boolean),'closed');labels++;
  for(let [n,m] of hits.values()){let h=n+','+Math.abs(m);net[h]=(net[h]||0)+1;counts[n]=(counts[n]||0)+1;inc+=n;sq+=n*n;signedsq+=m*m;entries++;}
 }
 assert(N===192&&counts[1]===240&&counts[2]===48&&counts[3]===48);
 assert(net['1,1']===240&&net['2,2']===48&&net['3,1']===48&&Object.keys(net).length===3);
 assert(inc===480&&sq===864&&signedsq===480);
 assert(240+48+48===336&&336*2===7*96&&inc*2===5*192&&sq*2===9*192&&signedsq*2===5*192);
}
assert(3*47*25>7*384);
assert(3*7*25-9*8>2*8*25);
assert(3*47*25-7*384>2*384);
assert(8*100<7*115);
assert(5*4096>256*31);
console.log(`PASS labels=${labels} translatedWordHits=${entries} scalarConstants=5`);
