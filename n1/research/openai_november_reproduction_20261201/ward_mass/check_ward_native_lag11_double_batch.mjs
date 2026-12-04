import assert from 'node:assert/strict';
let n=0;
const N=36,j=11,wrap=t=>(t%36+36)%36;
const d=(a,b)=>Math.min(wrap(a-b),wrap(b-a));
const batch=[0,11].flatMap(t=>[0,12,24].flatMap(y=>[0,12,24].map(z=>[t,y,z])));
for(const [i,[t,y,z]] of batch.entries()){
 let units=0;
 for(const [k,[s,v,w]] of batch.entries()){
  if(i===k)continue;
  if(y!==v||z!==w){assert.equal(Math.max(d(y,v),d(z,w)),12);units++;n++;}
  else {for(const u of [t,t+1])for(const r of [s,s+1]){assert.ok(d(u,r)>=10);n++;}
    units+=4;}
 }
 assert.equal(units,20);n++;
}
assert.equal((1000-2*78)*64-2*20*1000,219*64);n++;
assert.ok(219n*63n-4000n>155n*63n);n++;
const support=(ts,electric)=>new Set(ts.flatMap(t=>(electric?[-1,0,1]:[0]).map(d=>wrap(t+d))));
const lag=(ts,electric)=>{const s=support(ts,electric);return [...s].filter(t=>s.has(wrap(t+j))).sort((a,b)=>a-b);};
assert.deepEqual(lag([0,1],true),[]);assert.deepEqual(lag([0,1],false),[]);
assert.deepEqual(lag([0,1,11,12],true),[0,1,2,35]);assert.deepEqual(lag([0,1,11,12],false),[0,1]);n+=4;
const mark=t=>+[0,11].includes(wrap(t));
let magnetic=0,electric=0;
for(let t=0;t<N;t++){
 magnetic+=mark(t)*mark(t+j);
 electric+=(mark(t+1)-mark(t-1))*(mark(t+j+1)-mark(t+j-1));
}
assert.equal(magnetic,1);assert.equal(electric,2);n+=2;
console.log(n);
