# C15 operational fixed-output angular slice certificates and signed mass continuation

Original native first N6→2 AP lift, intercell temporal link x0=1→2,
full fixed V and native tag/noise from
c15_w5_native_angular_pf_envelope.md
9d1be2d67ef8a9a4646d2cf4f229fb174cd9b5ed7d1a7e03761e0ea6f71d0b30.
Physical β_W,z stay separate and independent of the bare mass.
Original canonical note15 Q4/Q5 pin
17afe8b9a789252b287ff4faab11af546ad16052.
This is a certificate interface, not acquisition of a true ambient
slice deck or inference of an E07/physical mass.

**Actual signed angular polynomials, not ratios at Pf zero.**
At fixed fine exterior and mass, the signed *unlifted* original
Pf factor p(q) on the selected temporal link q∈S³ is degree at
most 8 even if signed: the same rank-eight skew difference gives
four Pf wedge powers; no baseline inverse is needed for the
identity. Export those coefficients by exterior Pf minors,
or a certified low-rank congruence when a nonsingular base exists.
The lifted Pf has its own positive degree≤8 polynomial on the
lifted gap, but do not substitute it for the signed p. The six
actual Wilson staples give the genuine W and weight exp(W·q).
The exact conditional angular slice is
 ∫ p(q) exp(W·q) K_full(q,V) 1_{t∈J} dHaar(q),
where t is the actual column winding scalar, a real coordinate
of a Haar-translated q. K_full is the actual sum over all native
labels; its upper/lower evidence must refer to this same exterior,
same t bands, same V, same StepData and normalized complete tags.

**Short analytic contraction.** Rotate the winding axis to the
first Euclidean coordinate. Write q=(t,sqrt(1−t²)u), u∈S²,
W=(A,B) in these coordinates. First integrate the degree≤8
polynomial over u with its physical tilt:
 E_u[p(t,sqrt(1−t²)u)e^(sqrt(1−t²) B·u)].
This is a finite contraction of p's at most 495 polynomial
coefficients against ≤8 tensor derivatives of
  Z_2(v)=sinh(||v||)/||v||.
An implementation can align B with one transverse axis, average
exactly over the remaining circle using even Haar moments, and
reduce to scalar tilted moments E[y^k e^{r y}] with y uniform
[-1,1]. These are derivatives of sinhc(r), or use their analytic
power series to remove apparent cancellation at r=0. The outer
factor is (2/π)sqrt(1−t²) e^{At}. For rigorous 1D interval
quadrature it is convenient to set t=cos θ; this keeps both
sqrt endpoint factors analytic and the base angular density
becomes (2/π)sin²θ. A deterministic polynomial or interval
bin contraction is sufficient, no sampling.

Do NOT attempt to infer signed angular integral by pointwise
sign of the transverse-averaged p. For a robust K transport on
a t-band choose any center k(t)>0 with a VALIDATED interval
 |K_full(t,u)−k(t)|≤δ(t) simultaneously for all remaining
transverse u (once available, smaller interval subcells in u
may be used). It may come from actual complete native conditional
angular analysis of all tags with selector margins or a strict
whole-band verified enclosure. Then replacing K by k only in
the compute center has rigorous error
  ≤∫_J δ(t) (2/π)sqrt(1−t²)e^{At}
      · sqrt( F0(t) F2(t) ) dt,
where F0=E_u e^{v·u}, F2=E_u[p(t,sqrt(...)u)^2 e^{v·u}].
This is tilted Cauchy for the true conditional absolute signed
Pf, and F2 uses the same finite formula with degree ≤16.
Given K_lo,K_hi take arithmetic midpoint and half-width; if
δ is zero this is an exact same-law contraction. If all that
is known is the worst ratio 2^128, this invoice generally
does not certify a sign. This statement never substitutes a
positive tilt for native K without paying its real error.
When a K estimate is only an averaged interval and not a
uniform band envelope, it cannot be multiplied by the signed
transverse moment; one must instead export the actual joint
K,p moment or their covariance bound.

For symbolic precision budgeting, use the sphere derivatives
of positive series ∑ ||v||^(2j)/(2j+1)!; derivative tensor
orders ≤16 and |v|≤48, geometric tail after coefficient
ratios fall below one. A coarse absolute series method uses
scalar expansion of e^{r y} with |r|≤48 and multiplies by
exactly integrated polynomial score factors; after degree
n tail ≤48^(n+1)/(n+1)! /(1−48/(n+2)).
This constant can be multiplied by the actual absolute
coefficient/rotation envelope, not assumed relative to a
small signed margin. Summation can scale by a common positive
reference weight to keep p arithmetic stable. The verifier
uses an interval arithmetic signed raw check and exact
polynomial moments (not a simulated selector or numerical
native K scan).

**Mass-radius certificate once true slice data are known.**
Integrate all actual exterior fields and native evaluation
states with one common complete measure, or prove a suitable
uniform conditional positive lower bound for the full exterior
domain. For a known same-law signed lower margin d_* at mass
m0, divide by the positive true lifted mass A0 at that same m0,
so d_* bounds D(m0)/A0. Let M0 bound E_{lift,m0}|P0(m0)|, from
true signed polynomial slice data or the earlier Pf envelope.
For any s=|m−m0|<g=m0+γ and γ=1/54, set
 R_s ≥ sup_{actual U, |m−m0|≤s} ||D'(m;U)||,
 F(s)=(1+s/g)^7776.
Then one strict sufficient condition for all m in that interval is
 d_* > F(s)·96 R_s^95 · s/[g(g−s)] + (F(s)−1) M0.
Proof: actual lift T(m)=T(m0)+(m−m0)I has resolvent
difference ≤s/[g(g−s)], Q norm≤1. For the retained charge
Pf polynomial, |d Pf(A)[B]|≤96||A||^95||B|| by skew unitary
congruence to 2×2 singular blocks and differentiating; this
is valid even if A is singular. Fine lifted Pf ratio stays
positive and differs from 1 by ≤F(s)−1 via the singular value
bounds (1±s/g) for the relative matrix and Pf square root.
Since Wilson, native StepData and K are independent of m here,
both comparisons multiply the SAME reference law. Integrate
triangle decomposition to obtain the displayed sign test.
This mass-radius test also holds for a certified fixed
angular slice (then A0 is the true lifted integral on that
same fixed event), never for a tube changing with m.

In a real deck one may get a much sharper radius by the
same uncertain-K signed slice integration simultaneously
at all m (or with directly bounded mass derivative),
rather than using the universal large-dimensional F(s).
The test above establishes precisely how real d_* and
tight K budgets would certify a radius. No actual complete
p/W/K angular deck is available here, and it gives no
numerical physically relevant interval or true response
sign by itself. No sampling/GPU/Git.

