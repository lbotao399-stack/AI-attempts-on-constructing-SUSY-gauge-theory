import assert from 'node:assert/strict';
let checks=0;
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
const plus=([a,b],[c,d])=>Q(a*d+b*c,b*d), neg=([a,b])=>[-a,b], sub=(a,b)=>plus(a,neg(b));
const mul=([a,b],[c,d])=>Q(a*c,b*d), inv=([a,b])=>a<0n?Q(-b,-a):Q(b,a);
const div=(a,b)=>mul(a,inv(b)), abs=([a,b])=>Q(a<0n?-a:a,b);
const le=([a,b],[c,d])=>a*d<=b*c;
const eq=(a,b)=>{assert.deepStrictEqual(a,b);checks++}, ok=x=>{assert(x);checks++};
const pw=([a,b],n)=>Q(a**BigInt(n),b**BigInt(n)), bin=(a,b)=>{let x=1n;for(let k=1;k<=b;k++)x=x*BigInt(a+1-k)/BigInt(k);return x;};
const unit=Q(1),zero=Q(0);
for(let i=1;i<=128;i++){
 const b=Q(i+7,16), y=sub(unit,div(b,Q(8)));
 let s=zero;
 for(let n=1;n<=18;n++){
  s=plus(s,div(pw(y,n-1),Q(8)));
  eq(sub(inv(b),s),div(pw(y,n),b));ok(le(sub(inv(b),s),mul(Q(2),pw(Q(15,16),n))));
 }
}
// Certify binomial tail for rational square-root points X=1-u².
for(let h=2;h<=29;h++)for(let e=1;e<h;e++){
 const u=Q(e,h),x=sub(unit,pw(u,2));let poly=zero;
 for(let k=0;k<=17;k++){
  let c=Q(bin(2*k,k),4n**BigInt(k));ok(le(zero,c)&&le(c,unit));
  poly=plus(poly,mul(c,pw(x,k)));
  const error=sub(unit,mul(u,poly));
  ok(le(zero,error)&&le(error,div(pw(x,k+1),sub(unit,x))));
  ok(le(abs(sub(Q(-1),neg(mul(u,poly)))),div(pw(x,k+1),sub(unit,x))));
 }
}
function mat(n,f){return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)))}
const n=9, I=mat(n,(i,j)=>i===j?unit:zero);
const mm=(a,b)=>mat(n,(i,j)=>a[i].reduce((z,v,k)=>plus(z,mul(v,b[k][j])),zero));
const ma=(a,b)=>mat(n,(i,j)=>plus(a[i][j],b[i][j]));
const mc=(a,v)=>mat(n,(i,j)=>mul(a[i][j],v));
const diag=(a)=>mat(n,(i,j)=>i===j?a[i]:zero);
const path=mat(n,(i,j)=>i===j?Q(3):Math.abs(i-j)===1?Q(-1,2):zero);
for(let z=0;z<12;z++){
 const D=diag(Array.from({length:n},(_,i)=>(z>>i%4)&1?Q(-1):unit));
 const cov=a=>mm(mm(D,a),D), g=(b,terms)=>{
  const y=ma(I,mc(b,Q(-1,8)));let s=mc(I,Q(1,8)), p=I;
  for(let t=1;t<terms;t++){p=mm(p,y);s=ma(s,mc(p,Q(1,8)));}
  return s;
 };
 for(let k=1;k<=5;k++){const v=g(path,k);eq(cov(v),g(cov(path),k));for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(Math.abs(i-j)>=k)eq(v[i][j],zero);}
}
ok(le(Q(1,1984),Q(1,208)));
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++){
 // Proper cyclic color permutation, and then two sign flips, for a two-form.
 const C=[[0,a,b],[-a,0,c],[-b,-c,0]], f=x=>[x[1][2],-x[0][2],x[0][1]];
 const p=[1,2,0],s=[-1,-1,1],R=C.map((_,i)=>C.map((_,j)=>s[i]*s[j]*C[p[i]][p[j]]));
 eq(f(R).map(x=>x||0),p.map((v,i)=>(s[i]*f(C)[v])||0));
}
console.log(checks,'exact covariant locality / native polynomial approximation checks');
