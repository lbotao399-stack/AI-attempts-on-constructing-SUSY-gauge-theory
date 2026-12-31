# The common domain and the supersymmetry algebra

[Guide](README.md) · [Closed generators](OPERATORS.md) · [Joint form domain](FORMDOMAIN.md) · [Euclidean Ward proof](GAPS.md) · [Current limits](PROOF.md)

These results continue the construction in
[Steps 19, 28 and 30](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e958aa62187c293baa94044c5a5abf1d67488c0/paper/main.tex).
The inputs are the same [positive-time pairings and word
calculus](ChargeLimit/GapAction.lean) used for the closed generators.
Write $j$ for the dense map from the word sums into the Gram completion.
$Q_i$ and $R_i$ denote the left and reflected variations. $P_\mu$ is
the translation insertion with a lower index and $H=P_3$.
The symbols for the closed operators refer to closures taken from
word classes. A polynomial is always formed first on these classes.

## Which domain is common to all the polynomials?

For any [evolution](ChargeLimit/WordEvolution.lean) representing the shifts,
\[
 \mathcal D_\infty=\bigcap_{n\ge0}\operatorname{Dom} H^n
 =\{u\mid r\mapsto U(r e_3)u\text{ is }C^\infty\}
 =\bigcap_F\operatorname{Dom} \overline{F(Q,R)}.
\]
Here $H^n$ on the left means successive applications of the closed $H$.
The intersection on the right uses every finite noncommutative polynomial
with complex coefficients. The [definition](ChargeLimit/CoreSmooth.lean)
uses a sequence $u_0=u$, $Hu_n=u_{n+1}$ of actual Hilbert vectors.

1. The [weak graph test](ChargeLimit/CoreGraph.lean) for a formal pair
   $(A,B)$ is $\langle jBx,u\rangle=\langle jx,v\rangle$ for every
   word sum $x$. It characterizes the whole closed graph of $A$ by
   [maximality](OPERATORS.md). It also puts a composable pair of
   graph elements into the graph of the closed polynomial product.
2. Differentiate the positive-time pairing to
   [commute $H$](ChargeLimit/CoreCommute.lean) with every polynomial
   modulo the Gram radical. For an individual variation $A$, the trace
   estimate gives $\|jAx\|^2\le 4\|jx\|\|jHx\|$. Hence
   $\|jAx\|\le \|jx\|+\|jHx\|$. [Graph approximation](ChargeLimit/CoreApproximation.lean)
   gives [the bound on the full generator domain](ChargeLimit/CoreRelative.lean).
3. Apply $A$ to each $u_n$. The weak test against $Bx$ gives
   $H A u_n=A u_{n+1}$. Thus the smooth domain is invariant.
   Induction gives this for every polynomial. Conversely, apply the
   weak tests for the closed word polynomials $H^n$ to obtain an actual
   chain of successive applications. This proves
   [the intersection equality](ChargeLimit/CoreInvariant.lean).
4. The [strong derivative](ChargeLimit/CoreOrbit.lean) of
   $U(r e_\mu)u$ is $iU(r e_\mu)P_\mu u$ on its maximal domain. Iteration
   gives the [smoothness characterization](ChargeLimit/CoreDifferentiable.lean).
   Every axis has a smooth orbit on $\mathcal D_\infty$. All translations
   preserve the domain by the group law and the graph test for $H$.

The [endomorphism action](ChargeLimit/CorePolynomial.lean) on
$\mathcal D_\infty$ lies between the word action and its graph closure.
[Consequently](ChargeLimit/CoreClosed.lean) it has exactly the same
closure. Paired actions still satisfy the adjoint identity there.
In this algebra of endomorphisms one has the literal [operator equations](ChargeLimit/CoreAlgebra.lean)
\[
 Q_iR_j+R_jQ_i=2\sum_{\mu=0}^3 \sigma^\mu_{ij}P_\mu,\qquad
 P_\mu=\tfrac14\sum_{j,i}\sigma^\mu_{ji}(Q_iR_j+R_jQ_i).
\]
The $P_\mu$ agree on this domain with $-i$ times the indicated real
derivatives, in the convention of `Paper.QuantumTheory.momentum`.

## Ground vectors

[`Evolution.ground` and `Evolution.kernel`](ChargeLimit/CoreVacuum.lean) give
\[
 \operatorname{Fix}U=\ker H=
 \ker Q_0\cap\ker Q_1\cap\ker R_0\cap\ker R_1.
\]
These are the kernels of the closed operators. For $Hu=0$, take
word approximants with $jx_n\to u$ and $jHx_n\to0$. The squared norm
estimate forces all four actions to tend to zero. In reverse, use
the weak product test and Pauli inversion to obtain $P_\mu u=0$
for every $\mu$. The orbit derivatives vanish. No homogeneous
bracket, vacuum multiplicity hypothesis or mass gap is needed.

## One additional test for the same-chirality brackets

For each of the real spinors $\xi=(1,0),(0,1),(1,1)$, test
\[
   G\big(R_\xi x,S(t,0)Q_\xi x\big)=0
   \qquad\text{for all finite complex word sums }x .
\]
One $t>0$ per spinor suffices. Each entry uses a single variation
on each side. [`three_rays_iff`](ChargeLimit/CorePolarization.lean)
proves equivalence to vanishing of all $j(Q_i Q_j+Q_j Q_i)x$.
Indeed, move the outer action by reflection, then use complex
polarization of the diagonal in $x$. A [positive-time step is
injective](ChargeLimit/CoreFaithful.lean) by repeated halving and
strong recovery at zero. This removes the heat and detects
$j Q_\xi^2 x$. Polarizing in the two spinor indices completes the test.

There is a [one-component version](ChargeLimit/CoreRotation.lean).
Assume a word map $J$ reflecting Gram nullity, so that $jJx=0$
implies $jx=0$. Suppose, modulo the Gram radical,
\[
 Q_0J=cJ(Q_0+Q_1),\qquad Q_1J=cJ(Q_1-Q_0),\qquad c\ne0.
\]
For the usual quarter turn in this basis $c=1/\sqrt 2$.
Testing only $(1,0)$ suffices. Apply the first law twice to
deduce nilpotence for the sum, then repeat with the sum of the
two laws to get the other component. No continuous rotation group is
used. The two discrete transformation laws are additional input.

The [adjoint pairing](ChargeLimit/CoreNull.lean) now gives the other
chirality. Both homogeneous anticommutators vanish as endomorphisms
of $\mathcal D_\infty$.

## From infinitesimal commutation to translation covariance

The [two-component Jacobi identity](ChargeLimit/CoreJacobi.lean)
turns the left homogeneous bracket into
\[
 [Q_i,\{Q_j,R_k\}]=-[Q_j,\{Q_i,R_k\}].
\]
The case $i=j$ vanishes. Since the sum of the two diagonal mixed
brackets is $4H$, both diagonal brackets commute with each $Q_i$.
When $i\ne j$, $k$ equals $i$ or $j$, so Jacobi and the diagonal
cases exhaust the possibilities. The proof for $R_i$ uses its
own homogeneous relation. Pauli inversion then gives
[commutation with all four generators](ChargeLimit/CoreCentral.lean).

Core commutation alone would leave a domain problem. For a polynomial
$A$, use the bounded [regularization](ChargeLimit/CoreHeat.lean)
$L_t=K_t A$, $K_t=S(t,0)$ on the completion. It respects each entire
closed momentum graph, by approximation on that graph. A strong
[orbit uniqueness argument](ChargeLimit/CoreTrajectory.lean) using
translated test words shows that $L_t$ [commutes with the group](ChargeLimit/CoreIntertwine.lean).
For a closed graph pair $(u,v)$ of $A$, the pair
$(K_t U(a)u,U(a)K_t v)$ therefore belongs to that graph.
Remove $t$ by closedness. [`Evolution.translation_iff`](ChargeLimit/CoreCovariance.lean)
gives the equivalence in both directions. The time direction
alone requires only the original pairings and calculus.

## Scope

These tests give a common domain for polynomial actions derived from
the Euclidean variations. They do not assert that arbitrary products of
separately closed operators are closed. Establishing the chiral test
from the regulated currents, identifying the physical weak limits,
constructing the fields and verifying the remaining Lorentz,
interaction and signed-measure inputs are separate obligations.
