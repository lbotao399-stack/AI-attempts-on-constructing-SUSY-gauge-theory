import assert from 'node:assert/strict';
const deg=[3,3,2,2];
function match(xs){
 if(!xs.length)return [[]];
 const out=[];
 for(let j=1;j<xs.length;j++)for(const rest of match(xs.slice(1,j).concat(xs.slice(j+1))))out.push([[xs[0],xs[j]],...rest]);
 return out;
}
function perm(xs){if(!xs.length)return [[]];return xs.flatMap((x,i)=>perm(xs.slice(0,i).concat(xs.slice(i+1))).map(r=>[x,...r]));}
function sign(p){let k=0;for(let i=0;i<p.length;i++)for(let j=i+1;j<p.length;j++){
 const [a,b]=p[i],[c,d]=p[j];if(a<c&&c<b&&b<d||c<a&&a<d&&d<b)k++;
 }return k%2?-1:1;
}
const all=match(Array.from({length:10},(_,i)=>i)), sizes=[];
let n=0;
for(const order of perm([0,1,2,3])){
 const block=order.flatMap(j=>Array(deg[j]).fill(j));
 const active=[];
 for(const m of all){
   if(m.some(([a,b])=>block[a]<2&&block[a]===block[b]))continue;
   const reach=new Set([0]);
   for(let k=0;k<4;k++)for(const [a,b] of m){
     if(reach.has(block[a]))reach.add(block[b]);if(reach.has(block[b]))reach.add(block[a]);
   }
   assert.ok(reach.has(1));n++;
   if(reach.size===4){assert.ok(m.every(([a,b])=>block[a]!==block[b]));assert.equal(m.length,5);n+=2;active.push(m);}
   else{
    const a=m.filter(([i])=>reach.has(block[i])), b=m.filter(([i])=>!reach.has(block[i]));
    assert.equal(sign(m),sign(a)*sign(b));n++;
   }
 }
 sizes.push(active.length);
}
assert.ok(sizes.every(x=>x===sizes[0]));n++;
for(const p of perm([0,1,2]))for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){ assert.ok(p[i]!==p[j]);n++; }
console.log({checks:n,connected:sizes[0],pairings:all.length});
