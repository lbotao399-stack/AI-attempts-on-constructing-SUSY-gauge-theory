# B08.5 — Native first-response criteria at one or several Dirichlet scales

Fix the actual cutoff, action, marked weight \(w\), and fine gauge history in exactly the sense of the 13:42 packet. Let \(p=2k\), \(P_\sigma=\prod_{\rm pairs}(s_i^p+\sigma^p)^{1/p}\), \(\nu_\mu=wP_\mu/Z_\mu\), \(Y=P_0/P_\mu\), and
\[
 A(t)=\sum_i\frac{\mu^p e^{-pt}}{s_i^p+\mu^p e^{-pt}}\quad(t\ge0).
\]
Every scale observation is on the same history and the same large-scale tilt, not its own smaller-mass gauge average. All statements are valid on every fixed conditional fiber with finite positive \(Z_\mu\) and with the same original law.

## Two-scale equivalence for a uniform ratio

Given \(\rho\in(0,1)\), put \(A=A(0)\), \(B=A(-\log\rho)\). The 13:42 product bound gives \(Y\ge (1-B)_+^{1/p}\rho^A\). A complementary good-event bound follows just from the smaller response: if \(B\le b_0<1\), then each \(q_i(\mu)\le q_* = b_0/[\rho^p+(1-\rho^p)b_0]\). Concavity of \(\log(1-q)\) on \([0,q_*]\) gives
\[
 Y\ge \exp\!\left[-\frac{-\log(1-q_*)}{p q_*}A\right]
 \quad(0<b_0<1).
\]
Use either estimate. In particular a common event \(\{A\le M,\ B\le1/2\}\) of \(\nu_\mu\)-probability at least \(\kappa>0\) yields \(Z_0/Z_\mu\ge \kappa\,2^{-1/p}\rho^M\); the rest of the law may have large occupancy or exact zero modes.

Conversely, if \(Z_0/Z_\mu=\mathbb E_{\nu_\mu}Y\ge\delta>0\), then \(\nu_\mu(Y\ge\eta)\ge(\delta-\eta)/(1-\eta)\) for \(0<\eta<\delta\), since \(0\le Y\le1\). On \(Y\ge\eta\),
\[
 A\le p\log(1/\eta)=M,\qquad
 1-q_i(\mu)\ge\eta^p,\qquad
 B\le\rho^p\eta^{-p} A.
\]
The sum bound comes from \(-\log(1-q)\ge q\); for the last use \(q_i(\rho\mu)=\rho^p q_i(\mu)/(1-q_i(\mu)+\rho^p q_i(\mu))\). Taking \(\rho^p\le\eta^p/(2M)\) proves the common-event hypothesis. Thus on a family of cutoffs a bounded pressure ratio is equivalent to **some fixed pair of scales and fixed positive mass** of the common bounded-response event; it is not equivalent to global bounded expectation of \(A\).

## Logarithmic number of sampled scales for polynomial ratio

The two-scale lower estimate can lose a factor \(\exp[-O((\log b)^2)]\) if the necessary smaller-scale ratio \(\rho\) shrinks polynomially in cutoff \(b\). The monotone first-response sum avoids that loss. The derivative of \(\log P_{\mu e^{-t}}\) is \(-A(t)\), so \(-\log Y=\int_0^\infty A(t)dt\) (extended \(+\infty\) on a singular field; indeed then \(A(t)\ge1\)). For any fixed log mesh \(\Delta>0\) write \(A_j=A(j\Delta)\). On the event \(A_J\le1/2\),
\[
 \Delta\sum_{j=1}^{J}A_j
 \ \le\ -\log Y\ \le\
 \Delta\sum_{j=0}^{J-1}A_j+(\log2)/p.
\]
The first two terms are the lower/upper rectangular sums. The terminal tail is exactly \(-p^{-1}\sum_i\log[1-q_i(\mu e^{-J\Delta})]\), bounded by \((\log2)/p\) since \(\prod(1-q_i)\ge1-A_J\). This proves the direct bound \(Z_0/Z_\mu\ge 2^{-1/p}e^{-K}\nu_\mu(A_J\le1/2,\Delta\sum_{j=0}^{J-1}A_j\le K)\).

For the converse on \(Y\ge\eta\), the rectangular upper sum differs from the lower sum by at most \(\Delta A_0\), so it is at most \((1+p\Delta)\log(1/\eta)\). Also \(A_J\le e^{-pJ\Delta}\eta^{-p}p\log(1/\eta)\), hence choosing \(J\Delta\ge\log(1/\eta)+p^{-1}\log[2p\log(1/\eta)]\) ensures the terminal criterion. In particular a polynomial lower ratio \(c b^{-s}\) yields a polynomial-probability event, \(J=O(\log b)\), and \(K=O(\log b)\) by choosing \(\eta=c b^{-s}/2\). Conversely those event bounds give a polynomial lower ratio. Multiple sampled scales here are on the same native law, provide no independent-shell assumption, and require only first-response insertions. Native event probabilities and budgets remain unproved.

The exact rational replay verifies same-history factorization, monotonicity, the terminal union bound, and the response cap \(A_J\le e^{-pJ\Delta}A_0/Y^p\) when \(Y>0\). It uses 72,288 exact assertions including 312 singular mixtures of seven fixed probabilities. The continuous log quadrature bounds follow analytically from monotonicity.

```js
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const f=(a,b=1n)=>{const d=gcd(a,b);return [a/d,b/d];};
const add=(a,b)=>f(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=(a)=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>f(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>f(a[0]*b[1],a[1]*b[0]);
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const one=f(1n),z=f(1n,3n), zero=f(0n);
let checks=0, singular=0;
function check(v){if(!v)throw Error('check '+checks); checks++;}
const sum=A=>A.reduce(add,zero), prod=A=>A.reduce(mul,one);
const qz=(q,zj)=>div(mul(zj,q),add(sub(one,q),mul(zj,q)));
for(let d=2;d<=12;d++)for(let t=0;t<60;t++){
 const q=Array.from({length:7},(_,i)=>f(BigInt((t*(i+7)+13*i*i+17*i+7*Math.floor(t/4))%(d+1)),BigInt(d)));
 const A=sum(q), x=prod(q.map(v=>sub(one,v))); if(x[0]===0n)singular++;
 let zj=one, last=A;
 for(let j=1;j<=8;j++){
  zj=mul(zj,z);
  const r=q.map(v=>qz(v,zj)), B=sum(r), y=prod(r.map(v=>sub(one,v)));
  check(le(B,last));last=B;
  for(let i=0;i<7;i++){
   check(eq(sub(one,q[i]),mul(sub(one,r[i]),sub(one,mul(sub(one,zj),q[i])))));
   if(x[0])check(le(r[i],div(mul(zj,q[i]),x)));
  }
  check(le(sub(one,B), y));
  if(x[0])check(le(B,div(mul(zj,A),x)));
  else check(le(one,B));
 }
}
console.log({checks,singular});
```
