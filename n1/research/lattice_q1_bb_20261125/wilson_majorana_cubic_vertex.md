# Wilson–Majorana cubic vertex in integer link-origin phases

Use Wilson D_W as in [(2) of the regulator Ward packet](../stage30_20261124/wilson/ward/current_and_ward.md).
Take an incoming fermion mode p, a link mode A_mu(x)=A_mu(q) exp(i q.x)
based at its integer start site, and outgoing fermion momentum k=p+q.
At first order the forward transport is
[A_mu(x),psi(x+mu)] and the backward transport is
-[A_mu(x-mu),psi(x-mu)]. Both fermion shifts use the thermal seam
sign. Thus the coefficient in D_1, with the adjoint generator
ad(T_a) stripped, is

    V_mu(k,p) = [(1+gamma_mu) exp(-i k_mu)
                 - (1-gamma_mu) exp(i p_mu)] / 2.

In particular it is the outgoing momentum, not p or q alone, in the
backward hop. The equivalent midpoint spin polynomial is
gamma_mu cos((k_mu+p_mu)/2) - i sin((k_mu+p_mu)/2), multiplied
by exp(-i q_mu/2). Use the integer-origin form for exact arithmetic.

For a linear pure gauge link profile A_mu(q)=(1-exp(i q_mu)) theta(q),
direct expansion yields the exact finite-momentum identity

    sum_mu (1-exp(i q_mu)) V_mu(k,p) = D_0(p)-D_0(k).

This also follows from conjugating D_W by the infinitesimal
adjoint site gauge transformation. Let H(p)=D_0(p)^(-1).
Since F=C D_W and Omega=H C^(-1), the linear replacement
-Omega F_1 Omega in the oriented Majorana Wick sum is

    -H(k) V_mu(k,p) H(p) C^(-1)

with its adjoint generator. Contracting with the pure-gauge profile
must give (H(p)-H(k)) C^(-1). The free inverse is nonsingular at the
thermal momenta of the target fixture. No transpose of V or removal
of C^(-1) is implicit. This is the actual action vertex needed by the
[Majorana color reduction](majorana_color_reduction.md); the remaining
endpoint path tensor and spin-projected loop sum are not evaluated here.

Exact replay below independently applies the wrapped forward and
backward shifts to verify the Fourier form on every axis type and
checks the longitudinal identity for both the scalar and gamma
coefficients. Phases are powers of the twelfth root of unity.

```js
// Exponents of exp(i*pi/6); the matrices 1,gamma_mu are kept separately.
// The numerator is twice the vertex. Keep all arithmetic in Z[Z/12].
const mod=(x,n)=>((x%n)+n)%n;
const poly=(...terms)=>{
 const a=Array(12).fill(0);
 for(const [e,c] of terms)a[mod(e,12)]+=c;
 return a.join(",");
};
let terms=0;
for(const [L,step,s] of [[4,3,0],[6,2,1]]) {
 for(let P=0;P<L;P++)for(let Q=0;Q<L;Q++){
  const p=P*step+s, q=Q*step, k=p+q;
  for(let x=0;x<L;x++){
   const yp=mod(x+1,L), ym=mod(x-1,L);
   const sf=(s&&x===L-1)?-1:1, sb=(s&&x===0)?-1:1;
   // Act on the wrapped fermion at x+1 or x-1, stripping exp(i k x).
   const a=q*x+p*yp-k*x, b=q*ym+p*ym-k*x;
   // Represent a seam sign as a factor exp(i*pi).
   const ap=a+(sf===-1?6:0), bp=b+(sb===-1?6:0);
   if(poly([ap,-1],[bp,1])!==poly([p,-1],[-k,1]))throw Error("scalar hop");
   if(poly([a+(sf===-1?6:0),1],[b+(sb===-1?6:0),1])
      !==poly([p,1],[-k,1]))throw Error("gamma hop");
   terms++;
  }
  // Multiply the two coefficients by (1-exp(iq)), and compare to 2(D(p)-D(k)).
  if(poly([-k,1],[p,-1],[-k+q,-1],[p+q,1])
     !==poly([p,-1],[-p,-1],[k,1],[-k,1]))throw Error("longitudinal scalar");
  if(poly([-k,1],[p,1],[-k+q,-1],[p+q,-1])
     !==poly([p,1],[-p,-1],[k,-1],[-k,1]))throw Error("longitudinal gamma");
 }
}
if(terms!==280) throw Error("unexpected test count");

```
