const assert = require('assert');
const n=5, toks=4, opt=3, js=Array.from({length:toks*opt},(_,i)=>i);
const supp=j=>new Set([Math.floor(j/opt), (Math.floor(j/opt)+j%opt+1)%n]);
const union=(xs)=>new Set(xs.flatMap(j=>[...supp(j)]));
const spark=xs=>{if(!xs.length)return false;let S=new Set([xs[0]]);let update=true;while(update){update=false;for(const j of xs)if(!S.has(j)&&[...S].some(i=>[...supp(i)].some(x=>supp(j).has(x)))){S.add(j);update=true}}return S.size===xs.length};
const w=j=>BigInt((j*3+1)%7),u=j=>BigInt((j*5+2)%9);
const prod=xs=>xs.reduce((p,x)=>p*x,1n);
const dist=(o,x)=>Math.min((o-x+n)%n,(x-o+n)%n);
const W=(o,S)=>2n**BigInt(Math.min(...[...S].map(x=>dist(o,x))));
const key=(m,s)=>m+'/'+[...s].sort().join(',');
let c=0;
for(let o=0;o<n;o++){
 let original=new Map(),lifted=new Map();
 const add=(m,k,v)=>m.set(k,(m.get(k)||0n)+v);
 // literal ordered products with one differentiated position
 for(let k=1;k<1<<toks;k++){
  let I=Array.from({length:toks},(_,i)=>i).filter(i=>(k>>i)&1);
  const go=xs=>{if(xs.length===I.length){if(!spark(xs))return;let S=union(xs);
   const price=W(o,S)*3n**BigInt(S.size);
   for(const q of xs){add(original,key(k,S),price*u(q)*prod(xs.filter(j=>j!==q).map(w)));c++}
   return;}for(let a=0;a<opt;a++)go([...xs,I[xs.length]*opt+a])};go([]);
 }
 for(let k=1;k<1<<js.length;k++){
  let J=js.filter(j=>(k>>j)&1),I=new Set(J.map(j=>Math.floor(j/opt)));
  if(I.size!==J.length||!spark(J))continue;
  let K=[...I].reduce((v,i)=>v|(1<<i),0),S=union(J);
  for(const q of J){const base=u(q)*prod(J.filter(j=>j!==q).map(w));
   const a=W(o,S)*3n**BigInt(S.size),b=W(o,supp(q))*prod(J.map(j=>3n**BigInt(supp(j).size)));
   assert(a<=b);add(lifted,key(K,S),a*base);c++}
 }
 assert.equal(original.size,lifted.size);
 for(const [k,v] of original){assert(v===lifted.get(k));c++}
}
console.log('PASS '+c+' exact lifted marked-rail checks');