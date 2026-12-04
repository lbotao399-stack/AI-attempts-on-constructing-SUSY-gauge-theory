import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];};
const add=([a,b],[c,d])=>q(a*d+b*c,b*d),sub=([a,b],[c,d])=>q(a*d-b*c,b*d),mul=([a,b],[c,d])=>q(a*c,b*d),div=([a,b],[c,d])=>q(a*d,b*c);
const P=([a,b],k)=>q(a**BigInt(k),b**BigInt(k)),le=([a,b],[c,d])=>a*d<=b*c,lt=(a,b)=>le(a,b)&&!le(b,a);
const abs=([a,b])=>q(a<0n?-a:a,b),one=q(1),zero=q(0),two=q(2);
const R=(x,k,K)=>div(add(P(x,k),P(x,K-k)),add(one,P(x,K)));
let checks=0;const check=x=>{assert(x);checks++;};
for(let K=2;K<=18;K++)for(let k=1;k<=K/2;k++)for(let n=2;n<=20;n++)for(let j=0;j<=n;j++){
 const x=q(j,n),d=add(one,P(x,K)),a=add(P(x,k),P(x,K-k));
 const np=add(mul(q(k),P(x,k-1)),mul(q(K-k),P(x,K-k-1)));
 const num=sub(mul(np,d),mul(mul(q(K),P(x,K-1)),a));
 const dr=div(num,P(d,2));
 check(le(zero,dr)&&le(dr,q(K)));check(le(zero,R(x,k,K))&&le(R(x,k,K),one));
 const y=q(n-j,n),gap=abs(sub(x,y)),diff=abs(sub(R(x,k,K),R(y,k,K))),eps=q(1,2*K);
 check(le(diff,mul(q(K),gap)));
 const F=div(sub(diff,mul(q(K),eps)),sub(one,mul(q(K),eps)));
 check(le(F,le(gap,eps)?zero:one));
}
const D=sub(R(q(17,20),5,10),R(q(9,20),5,10));
check(lt(q(704,1000),D));
check(lt(q(408,1000),mul(two,sub(D,q(1,2)))));
// Outward G3 and G6 intervals from AP_NATIVE_COMPACT_CLOCK_BAND_INFERENCE, common 1e-40 factors cancel.
const fm=[[643593230326198880883979457172911645n,643593230326198880883979457172911648n],
[31948355048187928990501587402598n,31948355048187928990501587402600n]];
const fp=[[643037242244501594140151085034581798n,643037242244501594140151085034581801n],
[31903167385206012023601940003138n,31903167385206012023601940003139n]];
const dlo=sub(q(fm[1][0],fm[0][1]),q(fp[1][1],fp[0][0]));
check(lt(q(273,10n**10n),dlo));
check(lt(q(273,10n**11n),div(dlo,q(10))));
console.log(checks+" exact paired AP transport inequalities and directed checks");
