import assert from 'node:assert/strict';
const G=(a,b)=>b?G(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=G(a,b);return[a/g,b/g];};
const plus=([a,b],[c,d])=>Q(a*d+b*c,b*d),mul=([a,b],[c,d])=>Q(a*c,b*d),sub=(a,[b,c])=>plus(a,[-b,c]),div=([a,b],[c,d])=>Q(a*d,b*c),sq=a=>mul(a,a);
const sum=a=>a.reduce(plus,Q(0));let checks=0;
for(let L=0;L<=9;L++)for(let t=2n;t<=15n;t++)for(let c=-4n;c<=4n;c++){
 const v=Array.from({length:L+1},(_,k)=>Q(1n,t**BigInt(k))),S=sum(v.map(sq)),v0=v.map(q=>div(mul(Q(c),q),S));
 assert.deepEqual(sum(v0.map(sq)),div(Q(c*c),S));checks++;
 const d=v.map((q,k)=>sub(Q(k===0?1:0),div(q,S)));
 assert.deepEqual(sum(d.map((q,k)=>mul(q,v[k]))),Q(0));
 assert.deepEqual(sum(d.map(sq)),d[0]);checks+=2;
 const f=v0.map((q,k)=>plus(q,mul(d[k],Q(3))));
 assert.deepEqual(sum(f.map((q,k)=>mul(q,v[k]))),Q(c));
 assert.deepEqual(sub(sum(f.map(sq)),sum(v0.map(sq))),mul(Q(9),d[0]));checks+=2;
 if(L===0){assert.deepEqual(f[0],Q(c));checks++}
}
console.log(checks+" exact finite alias projection checks");
