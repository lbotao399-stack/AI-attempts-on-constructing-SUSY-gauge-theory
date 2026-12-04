import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d), mul=([a,b],[c,d])=>q(a*c,b*d), neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b)), div=([a,b],[c,d])=>q(a*d,b*c);
const cmp=([a,b],[c,d])=>a*d-b*c;
const abs=x=>x[0]<0n?neg(x):x,one=q(1);
const un=(a,w,t)=>div(add(a,mul(w,t)),add(one,mul(a,mul(w,t))));
const bracket=(alphas,w)=>{let L=q(-1),R=q(1);for(let j=alphas.length-1;j>=0;j--){let l=un(alphas[j],w,L),r=un(alphas[j],w,R);[L,R]=cmp(l,r)<=0n?[l,r]:[r,l];}return [L,R];};
let n=0;
for(let i=-9;i<=9;i++)for(let j=-9;j<=9;j++)for(let k=1;k<=9;k++){
 const c=q(i,10),a=q(j,10),s=q(k,10),r=abs(c),v=mul(s,div(sub(a,s),sub(one,mul(a,s))));
 const [lo]=bracket([c,a],s),[,hi]=bracket([c,a],neg(s));
 assert.deepEqual(lo,un(c,one,v));assert.deepEqual(hi,un(c,one,neg(v)));
 const derivative=mul(s,mul(a,sub(one,mul(c,c))));
 const threshold=sub(add(mul(s,s),mul(sub(one,mul(s,s)),r)),mul(r,r));
 assert.equal(cmp(derivative,threshold)>0n,cmp(v,r)>0n);
 assert.equal(cmp(lo,q(0))>0n && cmp(hi,q(0))<0n,cmp(v,r)>0n);n+=4;
 for(const w of [s,neg(s)]){const alphas=[c,a,q(1,3),q(-2,3)];const [L,R]=bracket(alphas,w);
  const ends=[q(-1),one].map(t=>alphas.reduceRight((v,z)=>un(z,w,v),t));
  assert.ok(ends.some(t=>cmp(t,L)===0n)&&ends.some(t=>cmp(t,R)===0n));n++;
 }
}
assert.deepEqual(bracket([q(1,10),q(4,5)],q(-1,2))[1],q(-2,13));
console.log((n+1)+" exact mass-disk jet assertions");
