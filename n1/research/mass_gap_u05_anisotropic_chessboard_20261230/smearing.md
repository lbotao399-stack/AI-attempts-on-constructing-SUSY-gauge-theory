# A support-independent finite Schwartz estimate

The [localized estimate](operator.md) has constants
for a fixed family of labels and a fixed transverse
width. In [`OperatorBound`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L164-L171)
the constants must work for compact tests of arbitrarily
large spatial support. The following calculation removes
the localization without introducing the support radius.

## A sum in one slot

Let $a=a_0>0$. Use the smooth [grid partition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Tiles.lean)
and [cuts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Cut.lean) at centers $v_i=ai$,
$i\in\mathbb Z^4$. For a compact test $f$ a finite box
of indices suffices. The corresponding pieces $f_i$
sum to $f$ and each has support contained in both
$\operatorname{tsupp} f$ and the closed ball of radius
$2a$ around $v_i$.

Write $g_r$ for the maximum of the weight-zero
Schwartz seminorms through order $r$. Normalize a
piece by $g_r(f_i)$ and use zero when the gauge is
zero. Since the zeroth derivative is included, a
zero gauge implies $f_i=0$. [Windows](Windows.lean)
therefore has an exact finite expansion with
nonnegative coefficients $g_r(f_i)$.

[Superpose](Superpose.lean) proves linearity in one
slot directly under the ordered kernel integral.
For each summand that slot must be ordered relative
to the surrounding tests. This holds because its
support shrinks. The summands can overlap each other.
[Matrix](Matrix.lean) passes the expansion through
the two finite state sums.

Translate the normalized piece and both packets by
$(v_i)_0 e_0-v_i$. The time component of this vector
is exactly zero. [SpatialMove](SpatialMove.lean)
preserves both diagonal forms and the matrix element.
The translated piece is now in the required cube for
any fixed admissible $R>\max(4+2a,2+4a)$. This
one choice works for every $f,i,\varepsilon$ and
every pair of packets.

## Summing all the gauges

For the derivative order $r$ chosen from the label
family, use the finite seminorm

$$
 P_r(f)=\max_{k\in\{0,8\},\,0\le n\le r}
             \sup_x \|x\|^k\|D^n f(x)\|.
$$

For $x$ within $2a$ of $v_i$, each
$1+|i_j|\le(3+1/a)\max(1,\|x\|)$. Consequently

$$
 W_i=\prod_{j=0}^3(1+|i_j|)^2
 \le(3+1/a)^8\max(1,\|x\|)^8.
$$

[Decay](Decay.lean) bounds each derivative of $f$
through order $r$ on this ball by
$(3+1/a)^8 P_r(f)/W_i$. [Piecewise](Piecewise.lean)
uses the product rule with the uniform cutoff
derivative constant $D_{a,r}$ from `cutBound`.
Outside the ball the piece and its derivatives vanish.
Thus

$$
 \sum_i g_r(f_i)\le
 D_{a,r}(3+1/a)^8
 \left(\sum_{z\in\mathbb Z}\frac1{(1+|z|)^2}\right)^4 P_r(f).
$$

[Summation](Summation.lean) bounds every finite index
box by this same convergent series. There is no factor
for the number of tiles or the size of the support.

## Arbitrary labels and witnesses

[Generators](Generators.lean) chooses the reflection
orbit of one generator, multiplies its localized
constant by the displayed sum constant and uses
the same exponent $K$. [LinearCombination](LinearCombination.lean)
passes to the span. Scaling a label multiplies the
bound by the modulus of the scalar. Adding labels
uses the union of their seminorm sets, the sum of
their constants and the larger exponent, since
$0<\varepsilon\le1$. The spanning hypothesis gives
the estimate for every label.

Finally [Operator](Operator.lean) rewrites the supplied
reflection and motion witnesses and instantiates the
packets with the exact arrays and coefficients in the
graph. In particular, the seminorms, exponent and
constant are chosen before the test, distance, states
and witnesses.
