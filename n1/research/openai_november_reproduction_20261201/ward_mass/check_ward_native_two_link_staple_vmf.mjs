import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g];};
const mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c),add=([a,b],[c,d])=>q(a*d+b*c,b*d),sub=([a,b],[c,d])=>q(a*d-b*c,b*d);
const one=q(1),zero=q(0),pow=([a,b],n)=>q(a**BigInt(n),b**BigInt(n));let checks=0;
const ok=v=>{assert(v);checks++;},eq=(a,b)=>{assert.deepStrictEqual(a,b);checks++;};
const le=([a,b],[c,d])=>a*d<=b*c;
const fac=n=>{let a=1n;while(n>0){a*=BigInt(n);n--;}return a;};
// Positive Taylor coefficients of log derivative. For finite truncation the last rank is zero.
for(let t=1;t<=30;t++)for(let den=1;den<=4;den++){
 const x=q(t,den);
 let w=[],s=[],Z=zero,W=zero,S=zero,WS=zero;
 for(let n=0;n<=14;n++){
  const v=div(pow(div(x,q(4)),n),q(fac(n)*fac(n+1))),r=n<14?q(1,4*(n+2)):zero;
  w.push(v);s.push(r);Z=add(Z,v);W=add(W,mul(q(n),v));S=add(S,mul(r,v));WS=add(WS,mul(mul(q(n),r),v));
 }
 let cov=sub(mul(WS,Z),mul(W,S));
 let tpair=zero;
 for(let a=0;a<w.length;a++)for(let b=0;b<a;b++)tpair=add(tpair,mul(mul(w[a],w[b]),mul(q(a-b),sub(s[a],s[b]))));
 eq(cov,tpair);ok(le(cov,zero));ok(le(div(S,Z),q(1,8)));
}
// Exact polynomial moment coefficients of the sphere; Z'' and log lower cap combine.
for(let n=0;n<=20;n++){
 const moment=q(fac(2*n),4n**BigInt(n)*fac(n)*fac(n+1));
 if(n===0)eq(moment,one);
 else eq(div(moment,q(fac(2*n))),q(1,4n**BigInt(n)*fac(n)*fac(n+1)));
 if(n<20){
  const next=q(fac(2*n+2),4n**BigInt(n+1)*fac(n+1)*fac(n+2));
  eq(mul(next,q(2*n+4)),mul(moment,q(2*n+1)));
 }
}
// Candidate large-staple fields, claiming a uniform maximum only on the specified branch.
for(let b=14;b<=25;b++)for(let J=0;J<=b;J++)for(let K=4*b;K<=5*b;K++){
 const C=q(J*J*K*K,2*(K-J)**3), B=q(4*b);
 ok(le(C,q(8*b,27)));
 const varB=add(div(q(15,4),pow(B,2)),div(q(1,4),B));
 const exponent=mul(varB,C);
 ok(le(exponent,add(q(5,72*b),q(1,54))));
 ok(le(exponent,q(24,1000))); // exp(-e)>=1-e>0.976 for the strict bound
}
// Positivity of vMF gamma-tilt acceptance envelope over rational distances, using its squared form below 2.
for(let n=1;n<=20;n++)for(let k=0;k<=2*n;k++){
 const d=q(k,n),u=sub(one,div(d,q(2)));
 ok(le(pow(u,2),u));ok(le(zero,u));
}
console.log(checks+" exact native two-link envelope checks");
