# No mass-grid deterministic certificate for the finite native Ward denominator

Pin: original beta8 N6 AP unpinned Wilson–Majorana law and native source
order, #53 commit 9862aa2a5fe6493ebf35960501100dab6570dc5f;
ward_sample.py L23–89. Use the raw signed vacuum P and ordered bordered
cofactors Q_j, not inverse-valued marks at singular fields. Both are
polynomials in real m of degree at most 7776. Gauge-integrated
Z(m)=∫P exp(-8S)dH and A_j(m)=∫Q_j exp(-8S)dH have the same degree because
the Wilson gauge weight does not vary with m. Then unnormalized signed
D=A_c1 A_T2−A_c2 A_T1 and B=A_S2 A_T1−A_S1 A_T2 have degree <=15552.
Normalize by Z² only after separate proof that Z !=0. This method targets
the signed original integral; the absolute normalized mean need not be
polynomial and is not substituted.

## Constructive conditional quadrature with exact errors

All normalized quaternion coordinates, adjoint rotations, native clover
and skew Pfaffian coefficients are real/Gaussian rational polynomials
before gauge integration. For each plaquette scalar q in [-1,1], expand
w(q)=e^-16 exp(8(1+q)) as the degree-19999 Taylor polynomial times e^-16.
The truncated factor lies in [0,w(q)]⊂[0,1]. The uniform residual
is at most the Poisson(16) tail from k=20000, hence
 (3*16/20000)^20000 < (1/400)^20000 < 10^-50000.
For the product of all 7776 local factors, telescoping incurs total
error <10^-49996 in physical Wilson units. No independence was used to
bound the remainder. Factors can be kept local and eliminated by
conditional integration link by link; compile coefficients in a chosen
order, multiply only incident terms before eliminating, and preserve
linked separator indices until their own elimination. Conditional Haar
monomial integrates exactly to zero if any exponent odd; even exponent
vector 2a has integral prod_i (1/2)_(a_i)/(2)_(sum_i a_i), from the
S^3/Dirichlet law. This is a finite exact quadrature for each truncated
conditional polynomial, not finite-sample inference. The common
e^-124416 factor can stay symbolic (positive), or be enclosed outward in
physical units for intervals. Any optional truncation/compression of
intermediate tensors requires its own certified propagated error.
A generic four-dimensional separator can be enormous, and no tractable
rank bound or full integration has been demonstrated.

Native caps |P|<10^5059 and |Q_j|<10^5062 imply uniform physical-unit
errors <10^-44937, <10^-44934 for the two kinds of integrated polynomials.
Replacing both products in D or B costs at most
 4*10^5062*10^-44934 + 2*10^(-2*44934) < 10^-39871
uniformly on the physical mass cap. This is far smaller than the
illustrative D scale ~8e-6 multiplied by a certified Z² lower near
10^-18450, but that scale is not a true center, sign, or root.

## Interval certificate and fail case

Represent the integrated truncated A_j and Z by rational coefficient
polynomials plus uniform error; at most 7777 exact mass values recover
one such polynomial, although exact symbolic elimination can avoid even
these evaluations. If using interval values, include the full rational
interpolation inverse times the input radii, not merely node error.
Avoid inferring a small coefficient bound from an unknown numerator.
For each target cell [l,r], substitute m=l+(r-l)*x and turn the resulting
D or B polynomial into Bernstein degree d; from monomial p_j,
Bernstein coefficient b_k = sum_{j<=k} p_j * binom(k,j)/binom(d,j).
The convex hull gives a whole-cell interval for the truncated polynomial;
append global truncation and all coefficient/rounding/partition errors.
One strict sign across all coefficients is sufficient. If not, exact
de Casteljau subdivides while retaining enclosure; choose a finite node
budget and return UNKNOWN if intervals continue to intersect zero, a
genuine root occurs, or certified integration is unavailable. B requires
opposite strict endpoint signs while D and Z must be separately bounded
away from zero over the proposed bracket. No claim that this computes
the actual polynomial cheaply, but even ideal certification does not
require a 10^21 mass mesh or a derivative margin inferred from archive.
