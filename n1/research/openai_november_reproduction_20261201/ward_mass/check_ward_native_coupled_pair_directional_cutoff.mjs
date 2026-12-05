import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b)=>{const g=gcd(a,b);return[a/g,b/g];};
const d=(a,e=0)=>Q(BigInt(a),10n**BigInt(e));
const plus=([a,b],[c,d])=>Q(a*d+b*c,b*d);
const mul=([a,b],[c,d])=>Q(a*c,b*d);
const minus=(a,b)=>plus(a,[-b[0],b[1]]);
const div=([a,b],[c,d])=>Q(a*d,b*c);
const sq=x=>mul(x,x);
const lt=([a,b],[c,d])=>a*d<c*b;
const amin=d(149969,5),amax=d(149977,5),v=d(197287,9),D=d(6,3);
const prob=div(v,plus(v,sq(minus(amin,D))));
const X=[
 [d(175584,36),d(336435,32),d(198203,35),d(33382,34),d(1274348537,37),d(512,4)],
 [d(113229,36),d(206627,32),d(224523,35),d(20981,34),d(1443576564,37),d(369,4)]
];
for(const [H,K,leak,L,P,R] of X){
 assert.ok(lt(plus(div(sq(H),D),mul(sq(K),mul(D,prob))),sq(L)));
 assert.ok(lt(mul(amax,sq(plus(L,leak))),sq(mul(P,R))));
}
console.log({exactPostComparisons:4});
