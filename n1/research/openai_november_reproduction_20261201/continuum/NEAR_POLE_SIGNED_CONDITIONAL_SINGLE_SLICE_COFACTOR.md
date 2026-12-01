# Genuine conditioned original cofactor control on one native time slice

Use the actual periodic-gauge, temporal-AP adjoint \(SU(2)\)
Wilson–Majorana trace at \(|m|\le1/2592\), in particular at
\(m=-b/\beta_N\) for every fixed \(b>0\).
Condition on the spatial gauge coordinates of **one** slice,
then integrate all other gauge links with the original oriented
Pfaffian *before* taking any absolute value. The source
coefficients discussed below are not ratios by fixed-field
Pfaffians and make sense at their zeros.

## 1. Actual physical slice marginal and pointwise bounded source comass

Take \(A(g)=v(g)F(g)\) in the native spatial canonical frame,
\(T=A^{1/2}KA^{1/2}\), exactly as in the source transfer
construction. Extend the physical trace density by zero to
the ambient gauge/Fock Hilbert space if using Haar coordinates
rather than gauge orbit coordinates. It is positive trace-class:
\[
 \rho=\frac{\mathbf1_{\rm phys}T^N}{Z_m}.
\]
In the gauge coordinate direct integral, \(\rho\) induces a
positive Fock density \(R(g)\) on each fiber. One explicit
construction is to sum the pointwise rank-one Fock
operators of an eigenbasis of this positive trace-class
operator with its normalized eigenweights. The sum converges
in trace for almost every g, by Tonelli's theorem.
Thus the actual conditioned gauge marginal
\(w(g)=\operatorname{tr}_{\rm Fock}R(g)\) is nonnegative and
\(\int w(g)dg=1\). This is precisely the marginal of the
full original signed Pfaffian, not the absolute gauge law.
Testing against bounded gauge multipliers proves the equality
using the original transfer formula; gauge-variant coordinate
tests can equivalently be averaged over their gauge orbits.

Let \(C_{g,2k}\) denote the original undivided \(2k\)-source
cofactor tensor with all gluino arguments on this slice, after
integrating the whole gauge exterior and dividing by \(Z_m\).
Rows may be measurable functions of g only.
For arbitrary complex unit rows in their original finite
spin-color-space norm,
\[
 \boxed{\displaystyle
  \sup_{\|r_1\|,\dots,\|r_{2k}\|\le1}
      |C_{g,2k}[r_1,\dots,r_{2k}]|
 \le C^{2k}w(g)
 \quad\hbox{for almost every }g .
 }\tag{1}
\]
Here C is independent of cutoff, β, m in the cap, and number
of spatial sites. Thus the integrated **conditional absolute
comass** for every fixed degree is uniformly bounded in the
actual signed normalization, at the near-pole mass as well.
For k=1 this bounds the averaged compressed inverse operator
in the conditional tensor sense, but not the average of
\(\|D_W(U)^{-1}\|\) or the absolute-before-conditioning
cofactor \(F_1\).

For the proof, the original simultaneous same-slice coherent
Gaussian slot has outer-product form \(F=\int
|\!z\rangle\langle\bar z\!|\cdots\,d\bar z\,dz\).
Choose the prescribed canonical linear spin transformation
of the original Majorana row; it has a fixed norm bound and
a creation and annihilation part, each with its original
orientation. In one term of the expansion, move z variables
to the ket and \(\bar z\) to the bra with the actual
Grassmann order sign. The eigenstate equations map the
monomial to
\[
                     H_L\,F\,H_R ,
\]
where each H is the ordered product of the appropriate
linear CAR operators. This is a single simultaneous map at
the common site/slice, not a product of independently
normal-ordered field insertions. In particular any
coincident contractions of later CAR reordering are not
deleted. Each linear CAR factor has relative norms
\(\|F^{\pm1/2}c^\#(r)F^{\mp1/2}\|\le C\|r\|\):
use \(F=LL^\dagger\) with
\(L=e^R(\det B\,\Gamma(B^{-1}))^{1/2}\),
\(1+m\le B\le7+m\), and the bounded original annihilation
pair matrix. Conjugation by \(e^R\) changes a creator by
one bounded linear annihilator, with no higher term.
Second quantization gives just the one-particle B square
roots or inverses. The reverse orientation follows by
adjoints. The expansion into z and \(\bar z\) parts costs
at most \(2^{2k}\), absorbed in C; it introduces no Wick
factorial. Thus the actual relative marked operator
\(X_{2k}=F^{-1/2}M_{2k}F^{-1/2}\) has norm
at most \(C^{2k}\prod_i\|r_i\|\) pointwise.

The physical conditional pairing is
\(C_{g,2k}[r]=\operatorname{tr}R(g)X_{2k}(g)\)
from the original cyclic transfer formula with one
guarded slice insertion. For nonsinglet row components
the inherited physical projection is part of R; the
tensor then contracts equivariantly with the intended source.
This equality can first be checked for arbitrary bounded
gauge tests and polynomial row coefficients, then extended
by density and the uniform operator bound. Apply positivity
of \(R(g)\) and finite-dimensional continuity in the unit
rows on almost-everywhere test configurations to get (1).
The underlying cofactor remains the polynomial coefficient
in the native Gaussian integral; no exceptional chart was
removed.

## 2. Physical conditional stability even when the marked slice is lifted

Apply the actual adaptive soft localized mass from the preceding
note to exactly the spatial slice on which the source sits,
with its real gauge-covariant spatial kernel and unchanged
native ordered source rows. The lifted slice is \(F'(g)\)
and satisfies
\[
 I\preceq F^{-1/2}F'F^{-1/2}\preceq e^{s(g)}I,\qquad
 s(g)\le C\,|B|_{\max}(a^{5/2}+aN^{-3})
\]
for the soft spatial local spectral projection of that note.
Crucially the coherent monomial map is *linear in F*:
the same pin now becomes \(H_L F' H_R\).
No derivative of the spectral lift is inserted as an original
stress or electric mark.
Sandwich the difference \(H_L(F'-F)H_R\) relative to F,
with the two original relative bounds on \(H_L,H_R\).
This gives for the two exterior-integrated tensors, **both
divided by the original signed \(Z_m\)**,
\[
 |(C'_{g,2k}-C_{g,2k})[r]|
 \le C^{2k}\big(e^{s(g)}-1\big)w(g)\prod_i\|r_i\|.
\]
Also \(0\le w'(g)-w(g)\le(e^{s(g)}-1)w(g)\).
Both comparisons use \(R(g)\) of the unchanged original
external slice history; the new relative operator is just
inserted at its slot. They do not presuppose a positive
unintegrated Pfaffian. For fixed B, this is uniform physical
total-variation stability for local marked coefficients
at scale \(O(a^{5/2})\), including the already combined
coincident Grassmann sources. It does not require an empty
collar. A positive lower bound for a *specific* projected
source coefficient is a separate issue if relative error at
that smaller denominator is wanted.

## 3. Two antipodal spatial slices, and the precise unequal-time loss

For even N the same comparison extends to two slices precisely
\(N/2\) apart. In the ambient gauge/Fock coordinate picture
the Hilbert–Schmidt kernel of \(T^{N/2}\) between g and h,
with the physical projection at the cut if necessary, is
\(A(g,h)\). The true unmarked joint density is
\[
   w(g,h)=Z_m^{-1}\|A(g,h)\|_{\rm HS}^2\ge0.
\]
For the two actual relative simultaneous source maps at
g,h, the conditional source is
\(Z_m^{-1}\operatorname{tr}(X_g A(g,h) X_h A(g,h)^*)\).
Thus its absolute value is at most the product of their
relative norm bounds times \(w(g,h)\), including arbitrary
adaptive independent rows of the two spatial gauges.
Here the histories outside each slice are integrated in the
original actual signed trace. For local lifts at both slices
expand the two relative source differences and sum; their
conditional cost is bounded by the same density times
\(e^{s_g+s_h}-1\).
These statements remain true for partial conditioning on a
finite subset of either **spatial** gauge slice by integration
of the positive density; normalization never passes through
an absolute value before exterior integration.

For other time gaps j, the two kernel factors are
\(T^j(g,h)\) and \(T^{N-j}(g,h)^*\), not adjoints of the
same half kernel. Applying only Hilbert–Schmidt Cauchy
and integrating the two gauge coordinates then costs
\[
               [Z_{2j} Z_{2(N-j)}]^{1/2}/Z_N.
\]
This genuine **thermal aspect ratio** is not controlled by
this argument at the native \(j=N/3\). For an already
factorized pair of bounded slice source operators, instead
one may use the ordinary unconditioned positive thermal
trace Hölder directly; no conditional total variation
claim at arbitrary unequal j is made.

## Applicability and the outstanding root gate

Equations (1) and its lift stability apply to local spatial
magnetic clovers, arbitrary spatial transport and the
original simultaneous one-slice Grassmann source contacts.
A bounded coil of adaptive same-slice spectral projector
rows is admissible as long as its actual row norm is bounded;
the shift of a singular fixed-field inverse is not being
bounded. For the full electric source the coefficient depends
on temporal links on neighboring slabs and may be a kinetic
generator rather than a fiberwise multiplication at this
slice. Likewise the high-travel source in the two-box
propagation problem depends on many time slices. Neither is
covered by treating its entire box as one slice. The proof
locates a valid interface that an actual time-travel cofactor
bound must extend, rather than giving an absolute-before-
conditioning replacement for the original signed Pfaffian.
No score change.
