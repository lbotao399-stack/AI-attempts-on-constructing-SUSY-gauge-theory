// Exact periodic partial-resolvent and concrete 36^4 separated-pair bounds.
import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];};
const plus=([a,b],[c,d])=>q(a*d+b*c,b*d), neg=([a,b])=>q(-a,b),sub=(a,b)=>plus(a,neg(b));
const m=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c);
const pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n));
const cmp=([a,b],[c,d])=>a*d-b*c, zero=q(0),one=q(1),two=q(2);
let checks=0;
const test=(b)=>{assert(b);checks++;};
for(let i=0;i<=24;i++)for(let j=0;j<=24;j++)for(let k=0;k<=24;k++){
 const u=[q(i,12),q(j,12),q(k,12)],w=u.reduce(plus),c=plus(q(1,2),w);
 const S=u.map(x=>m(x,sub(two,x))).reduce(plus),A=plus(plus(pow(c,2),one),S);
 test(cmp(A,m(q(5,2),c))>=0n);
}
for(let N=5;N<=36;N++)for(let h=2;h<=9;h++){
 const r=q(1,h), inv=q(h), c=q(3,4), A=m(c,plus(r,inv)), delta=m(c,sub(inv,r));
 const f=k=>{k=(k+N)%N;return div(plus(pow(r,k),pow(r,N-k)),m(delta,sub(one,pow(r,N))));};
 for(let d=0;d<N;d++){
  const lhs=sub(m(A,f(d)),m(c,plus(f(d-1),f(d+1))));
  test(cmp(lhs,d===0?one:zero)===0n);
 }
}
const coords=[0,12,24].flatMap(x=>[0,12,24].map(y=>[x,y]));
const periodic=x=>Math.min(Math.abs(x),36-Math.abs(x));
for(let i=0;i<coords.length;i++)for(let j=i+1;j<coords.length;j++)
 test(Math.max(...coords[i].map((x,k)=>periodic(x-coords[j][k])))===12);
test(cmp(div(q(44,3),sub(one,pow(q(1,2),36))),q(16))<0n);
const t=plus(q(78,1000),q(8,64));
test(cmp(t,q(203,1000))===0n);
test(cmp(sub(one,m(two,t)),q(594,1000))===0n);
const d=div(one,sub(one,q(156,1000))),q0=div(d,q(32)),eta=m(q(8),q0);
test(cmp(d,q(250,211))===0n);test(cmp(eta,one)<0n);
const bound=div(m(q(9*8*24),pow(q0,2)),m(q(4),sub(one,eta)));
test(cmp(bound,q(842,1000))<0n);
const perturb=div(q(1,20),m(q(1,2),sub(q(1,2),q(1,20))));
test(cmp(perturb,q(2,9))===0n);
test(cmp(sub(one,m(two,plus(t,perturb))),q(149,1000))>0n);
test(cmp(m(two,q(1,400)),q(1,160))<0n);
console.log(checks+" exact flat-dispersion, periodic Green, AP cluster packing and normalized log-margin checks");
