import assert from "node:assert/strict";
const abs=x=>x<0n?-x:x, gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const g=gcd(a,b);if(b===0n)throw Error("zero quotient");return [a/g,b/g];};
const add=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const neg=([a,b])=>[-a,b], sub=(a,b)=>add(a,neg(b)), mul=([a,b],[c,d])=>Q(a*c,b*d), div=([a,b],[c,d])=>Q(a*d,b*c), sq=a=>mul(a,a);
const pot=x=>x[0]>0n;
const sum=xs=>xs.reduce(add,Q(0));
const wt=(xs,f)=>sum(xs.map(x=>mul(x.z,f(x))));
const normalize=(xs,f)=>div(wt(xs,f),sum(xs.map(x=>x.z)));
const pairDelta=(xs,f,g)=>div(sum(xs.flatMap((x,i)=>xs.slice(i+1).map(y=>mul(mul(x.z,y.z),mul(sub(f(x),f(y)),sub(g(x),g(y))))))),sq(sum(xs.map(x=>x.z))));
const cov=(xs,f,g)=>sub(normalize(xs,x=>mul(f(x),g(x))),mul(normalize(xs,f),normalize(xs,g)));
const raw=(m,j)=>j===0?mul(Q(2),sub(mul(m[0],m[3]),mul(m[1],m[2]))):mul(Q(-2),add(mul(m[4],m[1]),mul(m[5],m[0])));
let checks=0;
for(let z=0;z<1200;z++){
 const X=Array.from({length:8},(_,i)=>{
  const a=Q(1+(z*7+i*13)%19),t=Q(1+(z*11+i*17)%23), r=Q((z*i*7+i*9+2*z)%39-19,11),us=Q((z*17+i*z*13)%49-24,13),uc=Q((z*7+i*11+i*z*7)%31-15,5),vs=Q((z*3+i*7+i*z)%23-11,7),vc=Q((z*29+i*z*2)%21-10,9);
  return {a,z:mul(a,t),r,u:[us,uc],v:[vs,vc],x:[t,mul(t,r),neg(mul(t,us)),neg(mul(t,vs)),neg(mul(t,uc)),mul(t,vc)]};
 });
 const means=ys=>Array.from({length:6},(_,i)=>sum(ys.map(x=>mul(x.a,x.x[i]))));
 const M=means(X),T=sum(X.map(x=>x.z));
 const C=Array.from({length:2},(_,i)=>X.slice(4*i,4*i+4)), D=Array.from({length:4},(_,i)=>X.slice(2*i,2*i+2));
 for(let j=0;j<2;j++){
  const f=x=>x.r,g=x=>x.u[j], co=cov(X,f,g);
  const local=normalize(X,x=>sub(mul(f(x),g(x)),x.v[j]));
  assert.deepEqual(mul(mul(Q(2),sq(T)),sub(local,co)),raw(M,j));checks++;
  const projection=(bins,h,g)=>pairDelta(bins.map(ys=>({z:sum(ys.map(x=>x.z)),f:normalize(ys,h),g:normalize(ys,g)})),z=>z.f,z=>z.g);
  const root=projection(C,f,g);
  const childCov=bs=>sum(bs.map(ys=>mul(div(sum(ys.map(x=>x.z)),T),cov(ys,f,g))));
  const levels=sum(C.map((ys,k)=>mul(div(sum(ys.map(x=>x.z)),T),projection(D.slice(2*k,2*k+2),f,g))));
  assert.deepEqual(co,sum([root,levels,childCov(D)]));checks++;
  assert.deepEqual(pairDelta(X,f,g),co);checks++;
  const A=means(X.slice(0,6)),B=means(X.slice(6)); B[0]=neg(B[0]);B[1]=neg(B[1]);
  const omega=(a,b)=>{const p=j===0?2:4;return j===0?mul(Q(2),sub(mul(a[0],b[p+1]),mul(a[1],b[p]))):mul(Q(-2),add(mul(a[1],b[p]),mul(a[0],b[p+1])));};
  assert.deepEqual(raw(A.map((v,i)=>add(v,B[i])),j),sum([raw(A,j),omega(A,B),omega(B,A),raw(B,j)]));checks++;
 }
}
for(const sign of [1,-1]){
 const X=[1,-1].map(r=>({z:Q(1),r:Q(r),u:Q(sign*r),v:Q(4*sign-1,4)}));
 const d=normalize(X,x=>sub(mul(x.r,x.u),x.v));
 const p=mul(Q(2),sub(d,cov(X,x=>x.r,x=>x.u)));
 assert.deepEqual(d,Q(1,4));assert.deepEqual(p,Q(1-4*sign,2));checks+=2;
}
console.log(checks+" exact covariance, signed complement and orientation identities");
