# The quadratic coefficient on the actual constrained SU(2) paths

[Verification](VERIFY.md) · [Relative gauge](FOREST.md) · [Signed force on optimal curves](SCORE.md) · [Haar coordinates](REDUCTION.md) · [Maxwell bounds](WHITNEY.md) · [Clover coefficient](CLOVERTREE.md) · [Equation signs](ADAPTER.md) · [Construction](CONSTRUCTION.md)

## Order of operations

Let $V(t)$ be any path of coarse gauge fields starting at the identity,
differentiable there in each matrix entry. Its physical velocities
are three real link fields $A^a$ in the basis $T_a=-i\sigma_a/2$.
For each such path, allow **all** fine paths $U(t)$ with the same
regularity at zero, $U(0)=1$, and

\[
 U_{s_x,i}(t)U_{s_x+e_i,i}(t)=V_{x,i}(t)
 \qquad\text{for every }x,i,t .
\]

Write $S_W=4\sum_{p:i<j}(1-\operatorname{Re}\operatorname{tr}U_p/2)$
and $K$ for the [real Schur minimum](WHITNEY.md), which counts both
orientations. The [least-value theorem](ChargeLimit/TreeMinimum.lean)
proves

\[
 \min_{U(\cdot)} \lim_{t\to 0,\ t\ne 0}
       \frac{S_W(U(t))}{t^2}
 =\frac14\sum_{a=1}^3 K(A^a).
\]

Every displayed limit exists and the least value is attained.
Here one minimizes **coefficients of curves**. A separate
[optimization theorem](OPTIMUM.md) proves the same limit when one
optimizes first over the complete fiber at every parameter. Both
statements concern fixed finite volume. Neither evaluates a conditional
partition function.

## Proof on the group

1. [Unitarity and determinant one](ChargeLimit/TreeCompleteness.lean)
   make every velocity at the identity antihermitian and traceless.
   [Pauli traces](ChargeLimit/TreeAlgebra.lean) give all three real
   coordinates. [`coordinates_iff` and `realize`](ChargeLimit/TreeAxes.lean)
   give uniqueness and a converse via an ordered product of three
   curves from `Paper.arc`. No commuting-color assumption is made.
2. [At the identity](ChargeLimit/TreeVelocity.lean), a product adds
   velocities and an inverse negates them. Hence the [actual two
   links and actual plaquette](ChargeLimit/TreeGauge.lean) give $D$
   and $d$ of the real problem, color by color. Conversely the
   [same Haar chart](ChargeLimit/TreeFiber.lean) leaves the other
   links alone and sets **each last half** to the inverse of the
   first times the prescribed coarse matrix. This realizes every
   fine velocity $B$ satisfying $DB=A$, even when the prescribed
   path has nonzero higher terms.
3. [The operator norm identity](ChargeLimit/TreeNorm.lean) is
   $\|\sum_a T_av_a\|^2=\sum_a v_a^2/4$. For $g\in SU(2)$, twice
   its plaquette energy is $\|g-1\|^2$. Applying the [difference
   quotient](ChargeLimit/TreeTrace.lean) to a based curve gives
   plaquette coefficient $|v|^2/8$ using only its first derivative.
   [Counting orientations](ChargeLimit/TreePlanes.lean) and
   [summing](ChargeLimit/TreeAction.lean) give
   $\sum_a E(B^a)/4$ for $S_W$. The characterization
   [`aligned_iff`](ChargeLimit/TreeMinimum.lean) says precisely
   when equality holds in the lower bound, namely when every color
   curl equals the unique minimizing fine curvature.

## The full cutoff weight

For the **actual** `Paper.wilsonWeight` write
$W_\beta=\prod_p e^{\beta s_p/2}k(s_p)$, where
$s_p=\operatorname{Re}\operatorname{tr} U_p$ and $k$ is the smooth
representative in `IsCutoff`. Define
$z_\beta=1+2k'(2)/(\beta k(2))$. The
[weighted least-value theorem](ChargeLimit/TreeWeighted.lean) gives,
for all sufficiently large $\beta$, simultaneously for all periods
and all these coarse paths,

\[
 \min_{U(\cdot)} \lim_{t\to0,\ t\ne0}
 \frac{4}{\beta t^2}\bigl(\log W_\beta(1)-\log W_\beta(U(t))\bigr)
 =\frac{z_\beta}{4}\sum_a K(A^a).
\]

[`Tangent.weight`](ChargeLimit/TreeWilson.lean) also gives the
individual curve formula at every nonzero $\beta$. The weight is
[positive near the base](ChargeLimit/TreeWeight.lean) on each
curve. [The divided difference](ChargeLimit/TreeCollar.lean)
of $\beta s/2+\log k(s)$ at 2 handles even those plaquettes which
remain exactly flat. The limit $z_\beta\to1$ gives a common threshold
for $z_\beta>0$. The size of the positive neighborhood and the
Taylor remainder on an arbitrary path are not claimed to be uniform.
A cutoff constant near the identity has $z_\beta=1$ already at finite
$\beta$. No such flatness hypothesis is used in the general formula.
