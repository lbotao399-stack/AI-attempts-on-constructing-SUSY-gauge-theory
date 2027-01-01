# A centered action on a translated section

[Exponential estimates](EXPONENTIAL.md) · [Physical integral](ACTUAL.md) · [Verification](VERIFY.md)

Let \(S(X)\) be the Wilson action on chart fields, **without** the factor
four in `Tree.wilson`. Let \(E\) embed the free coordinates and \(J\)
denote the product of the cosines of their middle angles. For an arbitrary
background \(X\), introduce
\[
 \Phi_\beta(X,u)=\beta\{S(X+Eu)-S(X)-DS(X)[Eu]\}-\log J(X+Eu).
\]
This identity holds throughout the unit chart. The definition in
[`phase`](ChargeLimit/FourthProfile.lean) uses an even smooth continuation
of each logarithmic Haar factor outside that chart.
[`phase_physical` and `phase_zero`](ChargeLimit/FourthScore.lean) identify
the function locally and at the vacuum. For a true stationary section
the linear subtraction is exactly zero. Keeping it in the ambient
extension permits differentiation without differentiating the optimizer.

## Uniform estimates before taking the logarithm

With \(D=N^4+\beta\sum_i u_i^2\), the following constants are independent
of period, background, probe direction and inverse coupling.

1. For \(\|X\|,\|u\|\le1\), the operator norms of the first four
   background derivatives of the continued phase are at most \(K D\).
   [`excess_bound`](ChargeLimit/FourthResidual.lean) actually allows
   arbitrary fixed derivative order for the subtracted Wilson part,
   with an order-dependent constant. The value and first transverse
   derivative vanish on the full horizontal axis. Differentiation
   along this axis preserves those two identities. The resulting
   quadratic bounds sum with incidence at most six.
   [`haar_bound`](ChargeLimit/FourthHaar.lean) treats the Haar sum separately.
2. Let \(F_Y(u)=D_X\Phi_\beta(0,u)[Y]\). On the cube, its exact free
   derivative in direction \(e_i\) is
   \[
     \beta (D^2 S(Eu)-D^2 S(0))[Y,Ee_i]
        -D^2\log J(Eu)[Y,Ee_i] .
   \]
   This is [`Region.partial_centered`](ChargeLimit/FourthDerivative.lean).
   No optimality of \(Y\) is needed for the cancellation.
   For \(\|Y\|\le1\), [`Region.column`](ChargeLimit/FourthColumn.lean)
   bounds the sum of squares by \(K\beta D\). Each link sees six faces
   and each face touches at most twelve free scalar coordinates.
3. If a constant half-turn about color 0 reverses \(Y\), simultaneous
   conjugation makes \(F_Y\) odd. [`scores`](ChargeLimit/FourthControl.lean)
   verifies all hypotheses of [`Controlled`](EXPONENTIAL.md) with a
   **single** \(K\) for every such \(Y\).
   [`Scores.exponential`](ChargeLimit/FourthControl.lean) therefore applies
   for every \(\beta\ge1\) and every reference cube of radius below one
   in the coercive chart. [`Scores.uniform`](ChargeLimit/FourthControl.lean)
   includes the cutoff boundary majorant at \(\beta\ge C\log N\).
