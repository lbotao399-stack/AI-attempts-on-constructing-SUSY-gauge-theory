import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){b=-b;a=-a;}const d=gcd(a,b);return[a/d,b/d];};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d), mul=([a,b],[c,d])=>Q(a*c,b*d), div=([a,b],[c,d])=>Q(a*d,b*c), neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b)),sq=a=>mul(a,a);
const dot=(a,b)=>a.map((x,i)=>mul(x,b[i])).reduce(add,Q(0));
const sum=a=>a.reduce(add,Q(0)), av=a=>div(sum(a),Q(a.length));
const comp=([a,b],[c,d])=>a*d-b*c;
let n=0;
for(let k=-5;k<=5;k++)for(let t=-6;t<=6;t++)for(let h=-7;h<=7;h++){
 const A0=[Q(2),Q(3),Q(4)], A=A0.map((x,i)=>add(x,Q(t*(i-1)+h,20)));
 const F=Array.from({length:3},(_,i)=>[add(mul(A0[i],Q(1)),Q(k*(i-1),10)),add(mul(A0[i],Q(2)),Q((k+t)*(1-i),30))]);
 const v=Q(1), a=av(A),a0=av(A0),I=[0,1].map(j=>av(F.map(f=>f[j]))), c=I.map(x=>div(x,a0)),mu=I.map(x=>div(x,a)), alpha=div(a0,a);
 const B=[[Q(1),Q(-1)],[Q(-1),Q(2)]], p=B.map(r=>dot(r,mu)), theta=dot(p,mu);
 assert.deepEqual(dot(p,c),div(theta,alpha));n++;
 for(const z of [[Q(2),Q(-1)],p,[Q(t+1),Q(h)]]){
  const dc=dot(z,c), m=dot(z,mu),f=F.map(row=>dot(z,row));
  const g=f.map((x,i)=>sub(x,mul(A0[i],dc))), D=A.map((x,i)=>sub(x,A0[i]));
  assert.deepEqual(av(g),Q(0));
  const var0=sub(av(f.map((x,i)=>div(sq(x),A[i]))),mul(a,sq(m)));
  assert.deepEqual(var0,sub(av(g.map((x,i)=>div(sq(sub(x,mul(D[i],dc))),A[i]))),mul(a,sq(sub(m,dc)))));
  const G=div(av(g.map(sq)),v), W=div(av(D.map(sq)),v);
  const excess=sub(var0,add(G,mul(sq(dc),W)));
  if(comp(excess,Q(0))>0n)assert.ok(comp(sq(excess),mul(Q(4),mul(sq(dc),mul(G,W))))<=0n);
  if(dc[0]===0n)assert.deepEqual(var0,av(f.map((x,i)=>div(sq(x),A[i]))));
  n+=4;
 }
}
console.log(n+" exact radial residual and orientation checks");
