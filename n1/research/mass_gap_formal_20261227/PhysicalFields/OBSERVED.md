# From scalar measurements to the angular coefficients

[Statement](README.md) · [Compact rotations](CIRCULAR.md) · [Reproduction](REPLAY.md)

The [direct theorem](LocalBounds/ObservedGap.lean#L24) and its [compact-test version](LocalBounds/ObservedGap.lean#L63) reconstruct the coefficient identities needed in the compact rotation argument. They take scalar measurements of the field at short distances. The field space can have infinite dimension. The result still assumes a finite local approximation in the sense of [Xu, Appendix B.3](https://arxiv.org/html/2612.20720v2).

## One fit for all spectators

Fix a test basis vector. Write $s_j(t)$ for the reading by spectator $j$ at logarithmic radius $t$ and $P_j$ for its linear evaluation on fields. The condition [localFit](LocalBounds/FiniteFit.lean#L24) requires one finite dimensional subspace $L$ and a family $x(t)\in L$ with
$$
P_j x(t)-s_j(t)\longrightarrow 0\qquad(t\to\infty)
$$
for every fixed $j$. The same $x(t)$ must serve all $j$. The threshold for a given tolerance can depend on $j$. Different basis vectors may have different spaces, dimensions and functions.

[FiniteFit](LocalBounds/FiniteFit.lean) compares two such choices by restricting the separating evaluations to the sum of the two finite dimensional spaces. A finite subset detects all vectors in that sum. Thus the difference tends to zero in norm after **any fixed linear readout** into a normed space. [JointFit](LocalBounds/JointFit.lean) uses the readout on a fixed energy band. The change in the error bound is the norm of the difference there. The two vectors and tolerance are still fixed before choosing the time smoothing index.

## Why asymptotic comparisons give exact coefficients

[FittedWord](LocalBounds/FittedWord.lean) combines the finitely many approximations. [FittedSpin](LocalBounds/FittedSpin.lean) uses two independently fitted columns for all spinors. The coefficients may grow and may satisfy linear relations. [WilsonTrace](LocalBounds/WilsonTrace.lean) takes a quotient by combinations tending to zero, then chooses a linear section. [WilsonColumns](LocalBounds/WilsonColumns.lean) and [WilsonModes](LocalBounds/WilsonModes.lean) show that this preserves the chosen finite part and every fixed readout up to $o(1)$. In these coordinates [WilsonLaws](LocalBounds/WilsonLaws.lean) upgrades the measured identities to exact coefficient equalities.

[AngularMeasurements](LocalBounds/AngularMeasurements.lean) and [FittedMotion](LocalBounds/FittedMotion.lean) reconstruct the displacement equation and rotation law. [MeanComparison](LocalBounds/MeanComparison.lean) recovers the three-index tensor for the mean. [ScalarComparison](LocalBounds/ScalarComparison.lean) transports the local chiral relation to the same finite part.

## Physical hypotheses still in use

For each spatial direction, [observedLines](LocalBounds/ObservedLines.lean#L75) uses the same separating family and finite part for the two columns, scalar and mean. One field $\psi$ must work in the chiral relation for all spectators. After subtracting the vacuum term, the scalar finite part must equal the readings of $\bar Q_1\psi$. This is an input.

The [ray conditions](LocalBounds/ObservedLines.lean#L50) retain the shell Ward identities, integration by parts, compact rotation comparisons, the displacement equation, an error bound on the physical unit band and recovery of the even radial word on all positive integer bands. The theorem leaves these physical estimates and the common field realization open.
