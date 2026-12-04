// node ward_native_anneal_innovations.mjs
import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const d=gcd(a,b);return [a/d,b/d];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d);
const sub=(x,y)=>add(x,mul(q(-1),y));
const f=[q(-1),q(5)], a=[q(1),q(1,2)];
const p0=[q(1,2),q(1,2)],p1=[q(2,3),q(1,3)],p2=[q(4,5),q(1,5)];
const dot=(x,y)=>x.map((v,i)=>mul(v,y[i])).reduce(add,q(0));
const Kh2=dot(p2,f),h1=a.map(w=>mul(w,Kh2)),Kh1=dot(p1,h1),h0=a.map(w=>mul(w,Kh1));
let paths=[];
for(let i=0;i<2;i++) for(let j=0;j<2;j++) for(let k=0;k<2;k++){
  const w1=a[i],w2=mul(w1,a[j]), y=mul(w2,f[k]), c1=mul(w1,sub(h1[j],Kh1)),c2=mul(w2,sub(f[k],Kh2));
  assert.deepStrictEqual(sub(sub(y,c1),c2),h0[i]);
  paths.push({i,j,k,p:mul(mul(p0[i],p1[j]),p2[k]),y,c1,c2});
}
const E=(f0,ps=paths)=>ps.map(p=>mul(p.p,f0(p))).reduce(add,q(0));
const V=f0=>sub(E(p=>mul(f0(p),f0(p))),mul(E(f0),E(f0)));
for(let i=0;i<2;i++){
  assert.deepStrictEqual(E(p=>p.c1,paths.filter(p=>p.i===i)),q(0));
  for(let j=0;j<2;j++)assert.deepStrictEqual(E(p=>p.c2,paths.filter(p=>p.i===i&&p.j===j)),q(0));
}
assert.deepStrictEqual(E(p=>mul(p.c1,p.c2)),q(0));
assert.deepStrictEqual(E(p=>p.y),q(1,8));
assert.deepStrictEqual(V(p=>p.y),q(173,64));
assert.deepStrictEqual(V(p=>sub(p.y,p.c2)),q(1,320));
assert.deepStrictEqual(V(p=>sub(sub(p.y,p.c2),p.c1)),q(1,576));

console.log('19 exact checks passed');
