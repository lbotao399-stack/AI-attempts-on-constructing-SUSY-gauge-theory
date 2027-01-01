# The signed Maxwell response on minimizing SU(2) curves

[Verification](VERIFY.md) · [Actual extrema](OPTIMUM.md) · [Integrated force](INTEGRATEDWARD.md) · [Finite overlap modes](DISPERSION.md) · [Equation convention](ADAPTER.md) · [Constrained coefficient](TREE.md) · [Real action](WHITNEY.md) · [Clover](CLOVERTREE.md) · [Construction](CONSTRUCTION.md)

## Result for the literal Wilson force

Take any [coarse path and exact two-link lift](TREE.md) attaining
the least quadratic coefficient for the full cutoff weight. Use
$T_a=-i\sigma_a/2$, coarse velocities $A^a$, $\beta\ne0$ and
$z_\beta=1+2k'(2)/(\beta k(2))>0$. The scalar collar $k$ is the
cutoff as a function of real trace. The sign condition holds for all
sufficiently large $\beta$. For one color write $A=A^a$,
$F_{ij}=\Delta_i A_j-\Delta_j A_i$ with forward differences and set

\[
 M_j(x)=\sum_i [F_{ij}(x)-F_{ij}(x-e_i)],\qquad
 (P B)_j(x)=\tfrac12[B_j(x)+B_j(x-e_j)] .
\]

Let $K(A,B)$ polarize the ordered constrained energy $K(A)$, and
$J_e(A)=-K(A,\delta_e)/2$. This is minus the directional derivative
of $K/4$ along a unit link. Denote the two [site coefficients](ADAPTER.md)
by $E$ (original positive log derivative) and $L_{\rm src}$ (actual
signed gauge term). Both include $4/\beta$. Then
[`Tangent.ward`, `actual_force` and `bound`](ChargeLimit/ScoreWard.lean)
give, componentwise and in the unnormalized counting norm,

\[
 E'(0)=z_\beta PJ,\qquad
 L_{\rm src}'(0)=2z_\beta PJ,\qquad
 \|L_{\rm src}'(0)-2z_\beta PM\|_2
 \le 1048640\, z_\beta\|\mathcal L^2 A\|_2 .
\]

Here $\mathcal L$ is the positive scalar lattice Laplacian on each
component. The constant is independent of the period. The result uses
every link and the actual logarithmic derivative **before** linearizing
in the path. Neither the path nor its first derivative has to be a
specified gauge representative of the minimizing curvature.

## Proof and sign test

1. For a path $f$ in SU(2) with derivative $X$, unitarity gives
   [the trace derivative](ChargeLimit/ScoreTrace.lean)
   $-\operatorname{Re}\operatorname{tr}((f(0)-1)^*X)$.
   For a two-parameter plaquette $f(t,s)$ based at 1 with physical
   velocities $v,w$, the [iterated derivative](ChargeLimit/ScoreMixed.lean)
   of real trace is $-v\cdot w/2$. Continuity of the inner velocity
   in $t$ suffices, because its multiplier vanishes at the base.
   No permutation of mixed derivatives is needed.
2. The [product and inverse rules](ChargeLimit/ScoreTurn.lean) apply to
   the [single fine link](ChargeLimit/ScoreNeedle.lean) on the correct
   side of either half. Its coarse projection is the unit edge.
   The [plaquette derivative](ChargeLimit/ScoreSlope.lean) pairs the
   two curls. Near the base the density is positive and the
   [log weight](ChargeLimit/ScoreLog.lean) has scalar derivative
   $\beta/2+k'/k$. Only its [value at 2](ChargeLimit/ScoreChain.lean)
   survives. [Polarization and the vertical normal equation](ChargeLimit/ScorePolar.lean)
   replace the unit lift by the minimizing lift in the pairing.
   Thus [`Tangent.force`](ChargeLimit/ScoreForce.lean) gives $z_\beta J$
   separately on each of the two original positive turns.
3. [Summation by parts](ChargeLimit/ScoreMaxwell.lean) identifies the
   unconstrained pairing with $-2M$. Expanding the difference against
   any $B$ gives $2\sum B(J-M)$ exactly. [Duality](ChargeLimit/ScoreDual.lean)
   and the [fourth-difference bound](WHITNEY.md) give
   $\|J-M\|_2\le524320\|\mathcal L^2 A\|_2$.
   [Averaging](ChargeLimit/ScoreAverage.lean) is contractive.
4. For $A_j(x+e_j)=A_j(x)$ one has
   [the exact pairing](ChargeLimit/ScoreWork.lean)
   $\sum A(PJ)=-K(A)/2$. At every period $N>1$ choose just
   $A^0_0(x)=1_{\{x_1=0\}}$, using zero-based indices.
   Its curl is nonzero. [`nonvanishing` and `tree_sign`](ChargeLimit/ScoreStripe.lean)
   give a site detected in **every spin row** and an actual optimal
   path and lane with $E'(0)\ne0$, $L_{\rm src}'(0)=+2E'(0)$ and
   $L_{\rm src}'(0)\ne-2E'(0)$. In particular, restricting to
   minimizing data does not remove the [sign issue](ADAPTER.md).

## Both equations in the same convention

For arbitrary complex coefficients $v,w$ take the paper response
with link coefficient $v$ and spin coefficient $w$. Subtract
$v$ times the separately tracked link variation of the fermion form,
then scale by $4/\beta$. For any complex linear probe $\phi$ on the
Grassmann algebra, [`Tree.equations`](ChargeLimit/ScoreRow.lean)
identifies the derivative of this expression under $\phi$ with

\[
 \phi\left(2v\sum_{j,a} z_\beta (PJ^a)_j(x)
     (\gamma_j\lambda^a_x)_\alpha
      - w X_\alpha(C^fG,D(1))\right).
\]

Here $G$ is the minimizing fine curvature and $X$ is the
[spin insertion](CLOVERTREE.md). Its centered coarse coefficient
has multiplier $-1/4$. The formula is for the displayed one-letter
part on the path. The omitted form variation, its Wick contractions,
nonlinear transport and signed integration require separate control.
The [uncentered integral identity](PUSHDOWN.md) is independent of
the choice of equation coefficients.
