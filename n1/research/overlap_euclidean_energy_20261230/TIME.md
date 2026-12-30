# From the reflected form to a common spectral calculus

## Which limits are used

[Reflection, equations (13)–(14)](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md#L760-L801)
use the internal order of each letter and the reversed order of the reflected
list. The [alphabet](OsClaim.lean) carries the spin row count, reflected label,
test support and admissibility predicate. [Signs](OsSigns.lean) keeps every
entry of each ordered list. No denominator associated to a letter is used.

At fixed period, [the closing estimate](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md#L919-L948)
needs arbitrarily late cutoffs with entrywise approximations by positive
semidefinite matrices. The cutoff matrix itself may be indefinite.
[Comparison](OsCone.lean) passes this condition to each limiting quadratic
form. The [error bound](OsBound.lean) uses the square of the sum of the moduli
of the coefficients. [Order inheritance](OsPreserve.lean) and [the two
limits](OsLimit.lean) retain the cutoff-then-volume order. The physical
comparison estimate for the actual hierarchy is still required.

[Changing both half-words](OsChange.lean) by finite linear combinations preserves
positivity if the corrected entries equal the indicated form. The result allows
contact terms and singular matrices. It requires an actual identity for every
entry. The [null submodule](OsQuotient.lean), [completion](OsSpace.lean) and
[vacuum](OsReconstruct.lean) realize the form, its norm-one empty word and
even–odd orthogonality.

## Translations and cyclicity

The [translation assumptions](OsMotionClaim.lean) concern the scalar functional,
the supports and the ordered labels. Uniform boundedness is asked for each
pair, over all forward times. [Halving and Cauchy–Schwarz](OsDyadic.lean)
give contraction on the algebraic domain. [Descent](OsFactor.lean) respects null
relations. [The action](OsMotionEnd.lean) consists of a spatial unitary
representation commuting with a self-adjoint contraction semigroup.
[Slab insertion](OsSlabEnd.lean) acts on the algebraic range of the quotient
map, has the reflected adjoint pairing and is closable there. Applying these
operators to the vacuum gives a total family.

Let $A=P(1)$. [Injectivity](OsInjective.lean) follows by repeated halving.
The regularized phase $z\exp(-it\log|z|)$ extends continuously to zero.
[Real time](OsRealEnd.lean) is first defined on the dense range of $A$.
It preserves the fixed space and commutes with every bounded operator
commuting with $A$. [Combining time and space](OsFourEnd.lean) produces
$U(x)$ for all four real coordinates. Its [uniqueness](OsFourClaim.lean)
is on the fixed realization of the form. For each positive slope the
[cone span is dense](OsConeEnd.lean). Each word eventually enters the cone
under integer forward shifts. Injectivity and self-adjointness let us pull
membership in its closed span back through those shifts.

## Energy and the sign of time

[Positive real powers](PwrEnd.lean) identify $P(s)$ with $A^s$ first by
positive roots and rational powers, then by continuity. [HeatCurve.analytic_time](HcvEnd.lean)
gives holomorphy of the upper-half-plane matrix elements
$\langle w,P(\operatorname{Im}z)U(\operatorname{Re}z\,e_0)v\rangle$.
The estimate for passing from the regularized range to arbitrary vectors
is uniform on the entire open half-plane.

For a covariant Poincaré representation the [vertical derivative](FoEPos.lean)
and contractivity imply nonnegative energy expectation. [Changing frames](FoECov.lean)
gives the forward-cone support condition. [Vacuum translations](FoEEnd.lean)
also follow from the Euclidean fixed-vector test for a smooth vector.
[Strip uniqueness](EuhStrip.lean) compares the analytic diagonal with the
Fourier–Laplace integral of the translation spectral measure. [Polarization](EuhMatch.lean)
identifies the entire heat family, including time zero when $P(0)=1$.
This comparison uses the same representation throughout.
