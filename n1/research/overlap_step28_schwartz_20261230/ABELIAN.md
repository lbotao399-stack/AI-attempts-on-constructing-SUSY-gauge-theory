# Uniform classical remainder for a fixed color

[Classical Schur problem](TREE.md) · [Free inverse](FREEINVERSE.md) · [Integrated fourth-order bound](QUARTIC.md)

Let \(A\) be a coarse link field with only the third color component,
indexed by \(2\) in Lean. This includes every real wave profile
in the [screening calculation](SCREENING.md). Denote the exact stationary
section at inverse perturbation parameter zero by \(X(A)\), the linear
Schur extension by \(Y(A)\), and the sum of the coarse component squares
by \(m(A)\). The norms below are componentwise sup norms.

For each fixed chart there are \(a,K,C>0\), independent of the period,
such that \(\|A\|\le a\) implies
\[
 \max(\|X(A)\|,\|Y(A)\|)\le K\|A\|,\quad
 \|X(A)-Y(A)\|\le C\|A\|^3,
\]
\[
 \left|4S_W(X(A))-\tfrac14\,\mathrm{effective}(A)\right|
       \le C\|A\|^2 m(A).
\]
The two estimates have their own constants. Intersecting the radii and
taking the larger error constant gives the displayed convention.
Here \(S_W\) is `Force.action` in link coordinates. The factor \(4\)
is the convention of `Tree.wilson`. The second statement concerns the
classical chart minimum. Identification with the global constrained
minimum uses the separate small-total-mass hypothesis in [JOINT](JOINT.md).

## Lean proof

* [Color constraint](ChargeLimit/ParityColor.lean) and
  [uniqueness](ChargeLimit/ParityLift.lean). The half-turn fixing the
  third color maps each admissible fiber into itself. Invariance and the
  strict variational inequalities force both optimizers to be fixed
  points. In particular a perpendicular color half-turn reverses both.
* [Stationarity](ChargeLimit/ParitySlope.lean) and
  [locality](ChargeLimit/ParityTile.lean). For each free component choose
  a half-turn reversing both the optimizer and that component. The
  Hessian tested against this pair is even in the base point. A
  mean-value identity on the segment to the optimizer and a second
  difference estimate on the six incident plaquettes bound each free
  component of the flat Hessian times \(X(A)\) by \(C\|X(A)\|^3\).
* [Restricted inverse](ChargeLimit/ParityBlock.lean) and
  [`cubic_section`](ChargeLimit/ParityUniform.lean). The difference of
  the optimizers is free. Applying the uniform inverse in sup norm
  avoids a square root of the volume.
* [Energy drift](ChargeLimit/ParityDrift.lean) and
  [Taylor's theorem](ChargeLimit/ParityValue.lean) bound each trial
  energy error by \(12M\|X\|^2\sum_i X_i^2\). The two trial fields
  have total squared mass controlled by \(m(A)\). Using the upper
  bound at the linear optimizer and the lower bound at the nonlinear
  one gives [`quartic_section`](ChargeLimit/ParityPinch.lean).
* [Polarization](ChargeLimit/ParityCompare.lean) controls the change of
  the integrated quadratic form. It only needs its diagonal bound on
  the reversed subspace. It uses no differentiability in \(A\) of the
  chosen stationary section.
