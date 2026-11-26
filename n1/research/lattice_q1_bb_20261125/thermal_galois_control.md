# Exact arithmetic and momentum routing on the thermal box

Consider the trivial-link 4^3 x 6 expansion with integer start-site
link phases. Strip external normalization factors; the vertices,
spin projectors, physical input parameters and propagator phases
in this statement must be rational expressions in the phases over
Q(i). In particular a real gauge parameter is taken rational for
the arithmetic test. The primitive twelfth root zeta = exp(i pi/6)
generates Q(i,sqrt(3)). Its automorphism zeta -> zeta^5 fixes i and
takes sqrt(3) to -sqrt(3). With the spatial grid fixed, this is the
permutation k4 -> 5 k4 modulo 2 pi.

This relabeling acts separately on the periodic and antiperiodic
grids. It preserves all linear routing constraints, and respects
the exclusion of the full zero gauge mode. Temporally, both grids
have two fixed modes and two two-cycles, so a complete independent
temporal loop sum can use four representatives if the integrand has
passed the conjugation check. The argument applies to the chosen
external temporal frequencies 0 and +/- pi/2; it does not apply to
a single probe with external frequency pi/6. Instead pi/6 gives a
conjugate comparison to 5 pi/6, conjugating all external data and
frequencies consistently. Do not use midpoint half-link phases
without first converting them to the integer-origin convention.
The result in these conventions is a Gaussian rational sum;
a spurious radical can expose a momentum or phase error, although
passing this check is not sufficient for a correct numerator.

## Independent gauge–Wilson routing control

Compute (1/V) sum_(q != 0) exp(i t q4) G(q)/H(q+p) on the box,
where the gauge symbol is G(q)^(-1) = sum(2-2 cos q_mu).
The massless Wilson denominator at r=1 is
H(k) = sum sin^2(k_mu) + (sum(1-cos k_mu))^2.
Set p=(pi/2,0,0,pi/2); t=0 and t=1 give respectively

    0.01952266382227547
    0.00321772420112614 - 0.00812033868637343 i.

There are 383 retained modes. As a different control, set p spatial
zero and retain the nonzero temporal strand only: its sum with
normalization 1/6 is 131/144 at t=0. The replay uses BigInt rational
arithmetic, verifies mode conjugation before addition, and checks
exact values. This is a free mixed-denominator test. The spin
numerator, Wick vertices, and matching are not included here.

```js
// Exact routing check, without spin bases or interacting vertices.
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b)*(b<0n?-1n:1n);return [a/g,b/g]};
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const neg=a=>q(-a[0],a[1]), mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>add(a,neg(b)), div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const real=r=>[r,q(0)], plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])];
const prod=(a,b)=>[add(mul(a[0],b[0]),mul(q(3),mul(a[1],b[1]))),
    add(mul(a[1],b[0]),mul(a[0],b[1]))];
const conj=a=>[a[0],neg(a[1])];
const inv=a=>{const s=sub(mul(a[0],a[0]),mul(q(3),mul(a[1],a[1])));
    return [div(a[0],s),div(neg(a[1]),s)]};
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const set=n=>Array.from({length:n},(_,j)=>j);
const cs=[1,0,-1,0], ss=[0,1,0,-1];
const ct=[q(1),q(1,2),q(-1,2),q(-1),q(-1,2),q(1,2)];
const st=[q(0),q(1,2),q(1,2),q(0),q(-1,2),q(-1,2)].map(s=>[q(0),s]);
const norm=(x,n)=>x.map(a=>div(a,q(n))).map(a=>a.join("/"));
function compute(p,axisOnly=false){
 let s0=real(q(0)), sr=real(q(0)), si=real(q(0)), count=0;
 const d=set(axisOnly?1:4);
 for(const a of d) for(const b of d) for(const c of d) for(const t of set(6)){
  if(a===0&&b===0&&c===0&&t===0)continue;
  count++;
  const a1=(a+p)%4, M=4-cs[a1]-cs[b]-cs[c];
  const h=[q(1+M*M+ss[a1]**2+ss[b]**2+ss[c]**2),mul(q(2*M),st[t][1])];
  const g=q(1,sub(q(8-2*(cs[a]+cs[b]+cs[c])),mul(q(2),ct[t]))[0]);
  // Use exact division: the integer gauge denominator is guaranteed here.
  assert(sub(q(8-2*(cs[a]+cs[b]+cs[c])),mul(q(2),ct[t]))[1]===1n,"gauge denominator");
  const w=prod(real(g),inv(h));
  const j=(5*t)%6;
  assert(eq(ct[j],ct[t])&&eq(st[j][1],neg(st[t][1])),"cycle");
  const hj=[h[0],mul(q(2*M),st[j][1])];
  const v=prod(real(g),inv(hj)), wbar=conj(w);
  assert(v.every((x,j)=>eq(x,wbar[j])),"Galois");
  s0=plus(s0,w);sr=plus(sr,prod(w,real(ct[t])));si=plus(si,prod(w,st[t]));
 }
 assert(count===(axisOnly?5:383),"mode count");
 assert([s0,sr,si].every(x=>x[1][0]===0n),"unpaired radical");
 const n=axisOnly?6:384;
 return [norm(s0,n)[0],norm(sr,n)[0],norm(si,n)[0]];
}
const a=compute(1),b=compute(0,true);
assert(a.join()===["17544001669777022030250577/898647942180882721411584000",
 "54940423405104935408221513/17074310901436771706820096000",
 "-3393473609710425113/417898038588580134585"].join(),"full routing fixture");
assert(b[0]==="131/144","temporal strand");

```
