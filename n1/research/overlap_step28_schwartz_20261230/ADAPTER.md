# Sign of the equation rows at fixed two-link data

[Two equations](EQUATIONS.md) · [Pushdown](PUSHDOWN.md) · [Channel](CHANNEL.md) · [Action](WHITNEY.md) · [Group paths](TREE.md) · [Verification](VERIFY.md) · [Signed force on optimal curves](SCORE.md)

## Proposed correction to Step 25

For the **response**, with the positive logarithmic derivatives
of (2) and the one-letter order of (9), the gauge multiplier is
**$+2$**. The multiplier $-2$ converts the **generator**. A second
minus is part of the response. The sign is observable on positive
Wilson data in every spin row, even after averaging both directions.

The comparison uses the following frozen texts.

* [Original force, (2) and (3)](../overlap_adjoint_20261205/ward20_current_and_defect.md)
  (blob `b329e53892664337843c780a5750c964309e57af`).
* [Original equations, (9)–(11)](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
  (blob `c7243f773b7215c5e43a3654569860108ad099b8`).
* [Two-link source note, final clarification](../native_referee_source_packet111_20261230/PR1639-Step25-actual-hard-two-tree-Ward-reading-pivot-and-force-normalization-dec30.md)
  (blob `3f89d8032a450371d4bc439ac0a4dc17c6826fad`) and
  [PR 1639, details.tex at 391dec4e5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/391dec4e50f14597f981812e0fc038c269f79af5/paper/details.tex#L642-L645).
  These give $-2$ for the second paper equation in synchronized
  spin and source conventions. The calculation below specifies the
  exact sign convention under which this needs to be changed.

The comparison imports neither an interacting-limit estimate nor a
choice of equation signs from these references. It tests the definitions
using the pinned [paper modules](VERIFY.md).

For a test **after global maximization** of the same cutoff weight,
[the optimized sign theorem](OPTIMUM.md) gives a nonzero distinction
in both chiralities for every allowed mode. It holds at every period
larger than one for all sufficiently large couplings $\beta$.

## Chain rule on the actual links

Keep a root $x$, direction $i$, color $a$ and the same odd factor
$Y_{ia}=\sum_s(\gamma_i)_{\alpha s}\lambda_{xsa}$ throughout.
Let $P=i\sigma_a$ and $T=-i\sigma_a/2$.
Write $\ell_+$ for the derivative of $\log W$ under the left
$P$ turn of the outgoing first edge and $\ell_-$ for its derivative
under the **inverse** right $P$ turn of the incoming last edge.
The root is $s_x=2x+1$ and these edges start at $s_x$ and $s_x-e_i$.

[`tangent`, `outgoing`, `incoming` and `push`](ChargeLimit/AdapterGenerator.lean)
use the actual `Paper.arc` and show that the original positive
left and right $T$ actions are obtained at speeds $-1/2$ and $+1/2$
in the two parameters. The same turns reach the intended coarse
links. Thus, on the common two-link law, the old coefficient and
the literal paper coefficient of $Y_{ia}$ are

\[
 E^{a}_i=\frac{4/\beta}{2}
 \left(-\tfrac12\ell_+ + \tfrac12\ell_-\right),
 \qquad
 L^{a}_i=\frac{4/\beta}{2}(-\ell_+ + \ell_-)=2E^{a}_i .
\]

The second expression includes the incoming orientation and the
overall minus. The [outgoing part of `Paper.response`](ChargeLimit/AdapterSpin.lean)
has that same overall minus before symmetrization. The [derivative
identity](ChargeLimit/AdapterGenerator.lean) uses rescaling of the
real parameter. At a zero of $W$ the undivided version uses
[$W\ell=\partial W$](ChargeLimit/EquationDensity.lean) with both
sides zero. No inverse density is needed there.

## Exact Grassmann identities

Let $E_L,E_H$ denote `Equation.linkRow` and `Equation.spinRow`,
including the response signs. Let $C_L$ be the full signed link
form variation [`correction`](ChargeLimit/AdapterSource.lean) and
$Y=\sum_{ia}E_i^aY_{ia}$. Let $F_f^T=-2F_f^{\rm Pauli}$ on the
**same fine clover**. Set
$X(F)=\sum_{ijta}F_{ij}^a(\gamma_i\gamma_j)_{\alpha t}(D\lambda)_{xta}$.
For nonzero $\beta$ and regular coarse links, Lean proves

\[
 (4/\beta)(E_L-C_L)=2Y,\qquad
 (4/\beta)E_H=-X(F_f^T).
\]

See [`normalized`](ChargeLimit/AdapterSource.lean) and
[`spin_normalized`](ChargeLimit/AdapterSpin.lean).
The latter includes the right derivative of the skew form and both
charge-conjugation factors in [`spin_identity`](ChargeLimit/CenterSpin.lean).
The same source order is used in both rows. Changing the common
one-letter phase preserves their relative sign. Defining the second
equation as **minus** the response instead would require carrying
that change into its contact and mixing coefficients.

The common coefficient in the fitted current is $\lambda$ and the
transported ratio is $q$. For $u=-\lambda q/2$ and $v=-4\lambda$
the [actual fitted identity](ChargeLimit/AdapterFitted.lean) is

\[
 (4/\beta)(uE_L+vE_H-uC_L)
 =\lambda\big[X(4F_f^T)-qY\big].
\]

The factor 4 here rescales the measured fine clover. The [clover calculation](CLOVERTREE.md) controls
its linearization relative to the centered coarse curvature by a
second-difference error on every minimizing velocity. This identity imposes no smallness assumption on $C_L$.
In particular its Wick contractions and the other contacts still
have to be estimated in an interacting marked calculation.

## A test that distinguishes the signs

[`sign`](ChargeLimit/AdapterSign.lean) proves that for every positive
period, every legal cutoff, $\beta>0$ and every root, there exists
a **single** configuration with $W>0$ and regular coarse links at
which $(4/\beta)(E_L-C_L)\ne-2Y$ for **all four** output spin
components. The proof uses no numerical example.

1. Turn just the outgoing link starting at the identity. Each
   affected [square has trace $2\cos t$](ChargeLimit/AdapterFaces.lean).
   The density starts positive and [vanishes by $\pi/2$](ChargeLimit/AdapterEndpoint.lean)
   by the operator-norm support condition.
2. The [mean value theorem on the density](ChargeLimit/AdapterMotion.lean)
   gives a negative outgoing derivative at an interior point.
   Nonnegativity forces the density there to be positive.
3. The incoming collinear link shares no active square with that
   edge, even at period one. Its [density curve is even](ChargeLimit/AdapterEven.lean).
   The incoming derivative is zero. This gives a [strictly positive
   old coefficient](ChargeLimit/AdapterWitness.lean).
4. [Grassmann differentiation](ChargeLimit/AdapterExtract.lean)
   extracts the corresponding row of the real Clifford contraction.
   Its square is the squared Euclidean norm times the identity.
   A nonzero real lane therefore cannot lose any entire spin row.

This pointwise witness concerns an **insertion**. For ordered external
tests, [`Push.invariant`](ChargeLimit/PushReadings.lean) proves
equality of the integrated uncentered sequences for arbitrary pairs of
equation coefficients, at each cutoff. The corrected sign therefore
leaves that comparison intact. The conditional bounds for centered
comparisons also compile with the corrected coefficients. The witness
alone says nothing about the size of a nonlinear correction, a
separated expectation or restoration in the limit.
