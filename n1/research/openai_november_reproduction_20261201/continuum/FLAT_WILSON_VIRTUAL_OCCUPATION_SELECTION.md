# A free Wilson far-virtual occupation test for linear gluino marks

In the translation-invariant quadratic flat Wilson reference, a far-internal
scalar insertion between near-equal external energies has a sharper
selection rule for the linear-gluino current than follows from gauge
singletness. The rule is specific to the free dispersion and one-gluino
mark; it is not an interacting Wilson cancellation.

Use the flat Majorana Hamiltonian with its ground energy subtracted,
tensored with the transverse quadratic gauge transfer. Its single
Majorana branch has energy \(E(k)=E(-k)\) independent of spin/color,
and the oscillator excitation energies are nonnegative. The relative
scalar mass mark at this quadratic reference is even, translation
invariant and quadratic in canonical CAR, plus an irrelevant scalar.
This follows either by differentiating the quadratic free action, or by
differentiating its Gaussian Fock transfer (the tangent of the invertible
Gaussian group is quadratic and multiplication by transfer square roots
is Gaussian). Its number-preserving terms are \(c^\dagger_{k,s}c_{k,s'}\)
and have exactly zero energy transfer. Its off-diagonal terms create or
annihilate a pair at \(k,-k\), of gap \(2E(k)\). The far-virtual multiplier
is zero on the former and does not change the occupation content of
the latter. These statements hold before the optional global singlet
projection; all invariant contracted observables preserve that projection.

The clover current at its leading gauge-quadratic free comparison is
a linear combination of a single gluino CAR row times a gauge oscillator
coordinate or momentum. The oscillator is irrelevant for gluino
occupation and can be arbitrary in the following rule. Consider a
far-virtual product \(P H Q A P\) or its adjoint as in the contact
expansion, where an internal index changed by \(H\) differs by
at least \(d\) in fine-step energy. The pair acted on by \(H\) therefore
consists of **two** modes each of energy at least \(d/2\). If \(H\)
annihilates the pair, its incoming endpoint had those modes
occupied. If it creates the pair, the adjacent one-row mark \(A\)
can remove at most one, leaving a hard mode at that external endpoint.
The argument also works when \(k=-k\) on the periodic lattice: a
nonzero same-momentum pair must occupy distinct internal labels.
Consequently at least one external endpoint has energy
\(\ge d/2\). If the external energy difference is constrained by
\(|E_i-E_j|\le R/N\), **both** must have energy
\(\ge d/2-R/N\). In a purely low absolute external block below
\(d/2-R/N\), the far-virtual term is identically zero. Centered
time shifts multiply energy entries and do not undo the selection.
The same selection applies with the two diagonal spectral weights
or mark order reversed; no thermal arc was dropped.

For the usual tuned flat reference \(m=\nu/N\) with nonzero
transverse oscillator spatial momenta, this places the near-external
far-virtual contribution in a thermally small part of the true free AP
trace. More precisely, use external windows of width \(O(1/N)\)
as in the convergent contact expansion. The lower energy bound just
proved may be imposed on both external spectral projections, with
only an additional \(O(1/N)\) window enlargement. For every positive
quadratic budget \(Y\) compressed to those external states,
\[
  { \operatorname{Tr}(X^N Y)\over Z_N}
 \le e^{-N(d/2-O(1/N))/2}\,{Z_{\lceil N/2\rceil}\over Z_N}\,
       \omega_{\lceil N/2\rceil}(Y)\,e^{O(d)} .
\]
One may use exactly the real half powers \(N/2\) and omit the last
rounding factor. This is an exact projector comparison of positive
operators in the same ground-normalized free transfer, not an
assumption on the interacting signed histories. The free
excitation partitions at both periods are uniformly bounded above and
below, with or without global singlets. The charge projection preserves
the vacuum and particle energies. Quadratic budgets for the
oscillator-coordinate/momentum marks and the bounded Fock scalar
are at most polynomial: the lowest nonzero oscillator energy is
\(c/N\), its thermal occupation at period \(N/2\) is uniformly
bounded, and the number of modes and all literal fine-stencil
multipliers are polynomial. Applying Cauchy–Schwarz on each
near-equal external window as in the contact expansion therefore
gives a polynomial times \(e^{-cNd}\) for this comparison. The
nonlinear current, cofactor contacts outside this quadratic free
comparison, and intermediate virtual shell are excluded from that claim.

This clarifies why a gauge-invariant bare-hole counterexample with
two quasiparticle flavors at unequal one-particle energies,
or an odd cubic pin, does not decide the actual free Wilson comparison.
In the interacting transfer neither momentum carried by an individual
quasiparticle nor its occupation number is an exact spectral label,
and there is no established interacting substitute for the projector
comparison or the free partition bound. No original Wronskian
estimate or score follows.
