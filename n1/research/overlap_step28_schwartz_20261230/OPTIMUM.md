# Optimizing the actual finite gauge weight before taking the limit

[Verification](VERIFY.md) · [Global fiber gap](GLOBALGAP.md) · [Relative gauge](FOREST.md) · [Nonlinear Hessian](SMALLCHART.md) · [Conditional concentration](LAPLACE.md) · [Integrated limit](INTEGRATED.md) · [Integrated rate](GAUGERATE.md) · [Quadratic coefficients](TREE.md) · [Signed force](SCORE.md) · [Chiral tests](DISPERSION.md) · [Construction](CONSTRUCTION.md)

## What can be interchanged

Let $P(t)$ be **any** coarse path through 1 with entrywise derivative
at zero and three real velocities $A$. At each $t$, independently,
optimize over the full, compact SU(2) fiber $B U=P(t)$, where $B$ is
`Paper.fermionLinks`. Use the original Wilson normalization
$S_W=4\sum_{p:i<j}(1-\Re\operatorname{tr} U_p/2)$ and the article's
cutoff weight $W_{\beta,c}$. Define

\[
 m(P)=\min_{BU=P} S_W(U),\quad
 M(P)=\max_{BU=P}W_{\beta,c}(U),\quad
 H(P)=\frac4\beta(\log W_{\beta,c}(1)-\log M(P)).
\]

[Both extrema exist](ChargeLimit/OptFiber.lean) for all coarse data.
For every positive period, with $K(A)=\sum_a K(A^a)$ in the
[ordered real Schur convention](WHITNEY.md),

\[
 \lim_{t\to0,\ t\ne0}\frac{m(P(t))}{t^2}=\frac{K(A)}4,\qquad
 \lim_{t\to0,\ t\ne0}\frac{H(P(t))}{t^2}
     =z_\beta\frac{K(A)}4,\qquad
 z_\beta=1+\frac{2 k'(2)}{\beta k(2)} .
\]

The second statement holds for every article cutoff and all sufficiently
large $\beta$. The threshold can be chosen before the period and the
path. The maximum is positive near zero. In the notation of
`ChargeLimit.Optimum`, [`exchange`, `weighted` and `for_cutoff`](ChargeLimit/OptExchange.lean)
give the limits together with the corresponding results for the
[least coefficients of differentiable lifts](TREE.md). Neither
formula presupposes a stationary chart.

## Automatic differentiability of optimal selections

Choose any global minimizer for $m$, or any maximizer for $M$, at
each $t$. No continuity, measurability or uniqueness of this choice
is imposed. Apply the unique [rooted tree transformation](FOREST.md)
at each $t$. The transformed path starts at 1 and is differentiable
there with derivative $D_*(A)$, the same linear minimizing lift in
both cases. The [action](ChargeLimit/OptPure.lean) and
[weight](ChargeLimit/OptMaximum.lean) theorems also allow any rooted
selection through 1 with cost no higher than the optimal cost plus
$t^2\epsilon(t)$, $\epsilon(t)\to0$. For the log cost this requires
positive weight eventually. The result says nothing about uniqueness
of the optimizer away from the base.

### Why excursions cannot lower the answer

1. Write $c(g)=k(\Re\operatorname{tr} g)$. On $[-2,2]$ take
   $C\ge\sup|k'|$. For $s=\Re\operatorname{tr}g$ with $k(s)>0$,
   the [one-sided logarithm estimate](ChargeLimit/OptCollar.lean) is
   \[
     \log k(s)-\log k(2)\le\frac{k(s)-k(2)}{k(2)}
       \le\frac{C}{k(2)}(2-s)\le\frac\beta4(2-s).
   \]
   The last inequality holds at large $\beta$. [Summing](ChargeLimit/OptReserve.lean)
   yields $S_W(U)\le2(4/\beta)(\log W(1)-\log W(U))$ on positive
   support, without any uniform lower bound on $k(s)$.
2. Compare to a differentiable feasible lift attaining the least
   coefficient. Its weight is positive near zero. The comparison
   and [logarithm bound](ChargeLimit/OptRate.lean) give
   $S_W(U(t))=O(t^2)$ for both problems. For the rooted fields
   [the global link estimate](ChargeLimit/ForestSU2.lean) therefore
   [bounds every matrix secant](ChargeLimit/OptCompact.lean)
   $(U_e(t)-1)/t$. The array is finite and lies in a compact ball.
3. Along any convergent subfilter the [product and inverse identities](ChargeLimit/OptSlope.lean)
   and the exact determinant-one relation
   $\operatorname{tr} X_t=-t\det X_t$ for each link secant show that the
   [limit is traceless antihermitian](ChargeLimit/OptAlgebra.lean).
   Its [three-color table](ChargeLimit/OptField.lean) $D$ satisfies
   the tree conditions and the exact linear restriction $BD=A$.
4. The [plaquette limits](ChargeLimit/OptTrace.lean) give
   [the exact quadratic cost](ChargeLimit/OptAction.lean) on this
   subfilter. Comparison with the trial lift bounds the kinetic energy
   of $D$ by $K(A)$. The [uniqueness estimate](ChargeLimit/ForestColors.lean)
   forces $D=D_*(A)$. [Compactness and identification](ChargeLimit/OptConverge.lean)
   now give a limit of the entire array, hence
   [ordinary differentiability](ChargeLimit/OptAutomatic.lean).

## Testing the sign on every global maximizer

[Both end turns](ChargeLimit/OptTurn.lean) commute with anchored gauge
changes. [The complete equation response, the clover, and the separate
variation of the fermion form](ChargeLimit/OptInvariant.lean) are
invariant. Thus the [signed response derivative and the Maxwell error](ChargeLimit/OptReadings.lean)
apply to the original maximizing fields, even for discontinuous gauge
choices.

[`signed` and `witnesses`](ChargeLimit/OptSign.lean) give a stronger
test of the [Step 25 sign](ADAPTER.md). For $N>1$ and sufficiently
large $\beta$, take the stripe velocity $A^0_0(x)=1_{\{x_1=0\}}$
and the explicit SU(2) coarse lift of this velocity. There exists a
single site at which, for **either chirality**, every antiperiodic
mode label, any nonzero centered step and any spin coefficient, some
matrix entry distinguishes the two gauge signs on **every** global
maximizing selection. The test subtracts the separately specified
form variation before differentiation, just as in [the joint
calculation](SCORE.md). The [nonzero projected gauge slot](ChargeLimit/OptDetect.lean)
uses the real Clifford square. Changing the sign at fixed spin
coefficient gives a different derivative for the very same insertion.

## Scope

The small-field limits are at fixed finite period and fixed $\beta$
where applicable. The threshold is period-independent. The argument
does not prove a volume-uniform Taylor remainder. $H$ is a cost
obtained from a **maximum**, whereas the coarse signed field theory
uses an integral. The latter requires control of fluctuations and
normalization. No Laplace approximation, thermodynamic limit or
restoration of supersymmetry follows from this exchange alone.
