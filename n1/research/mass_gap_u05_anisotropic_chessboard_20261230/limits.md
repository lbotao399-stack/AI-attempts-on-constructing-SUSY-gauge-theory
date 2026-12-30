# From the cutoff to a selected ordered word

Let $D$ be the notes at zero mass and $R$ the
renormalization of the selected trajectory. The two
subtractions supplied to
[`MassComparison`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L805-L808)
will be denoted by $z_D,z_R$. There are two distinct
limit arguments.

## One period and arbitrarily many marks

Fix a finite family of generating labels closed under
the reflections. [`ManyFields`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L33-L37)
gives $c,K,r$ and a tail of periods. Within a period on
this tail, the threshold in the cutoff $N$ **may depend
on the word**. Take any ultrafilter $\mathcal U$ finer
than the cofinal filter on $N$. For each word $w$
with an interior margin and positive separation, its
massless reading with subtraction $z_D$ is eventually
bounded. A closed ball in $\mathbb C$ is compact,
so there is a limit $g(w)$ on this same ultrafilter.

[Read](Read.lean) obtains this limit and the many-field
price for $L(w)=|g(w)|$, with $C=1+|c|$. [Inputs](Inputs.lean)
combines these with the cyclic and reflection rules.
Each application of positivity uses finitely many readings
on the same filter. No common cutoff for infinitely many
profiles is needed. The [finite estimate](strips.md)
applies here, including to words whose length grows with
the period. We never compare the masses for such words.

## Charging the one-point functions

For a time strip beginning at $t$ with width $\ell$,
[Room](Room.lean) imposes the following conditions.

* The marks have labels in the chosen family. They have
  separation at least $\kappa$, with $0<\kappa\le1$,
  and lie in $[t+\kappa,t+\ell-\kappa]$ in time.
* They lie inside a common spatial cube of width $R_s$
  centered at zero, with margin one. Each individual
  time support is within $R_s/2-1-a_0$ of some center
  $a$ that may depend on that mark.
* Derivative seminorms of weight zero through order $r$
  are bounded by $B\ge1$.

A **single** mark can move by $a_0\lfloor-a/a_0\rfloor$
in time to fit the cube of side $R_s$ in all directions
with margin one. The grid translation rule applies to
this singleton. Applying the four-axis estimate with
all widths $R_s$ gives [OneMark](OneMark.lean)

$$
 L([p])\le U=\exp(C R_s^4)\,C B.
$$

This bound has no dependence on $\ell$, $t$ or $\kappa$.
It is essential when the time strip has many insertions.

The ordered change of scalar is [ChargeShift](ChargeShift.lean).
For prefix $u$, suffix $v$ and mark $p$, set

$$
 A(u,[])=g(u),\qquad
 A(u,pv)=A(up,v)-g([p])A(u,v).
$$

If $|g(u)|\le Y$ for every subword $u$ of $w$, keeping
order, then
$|A([],w)|\le Y\prod_{p\in w}(1+L([p]))$.
The same recursion before the limit gives exactly the
word with its own means subtracted, by
[`finish`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Mixed.lean#L47) and
[`recentered`](Dual.lean). The zero-vacuum branch
uses the totalized quotient of the input definition,
in which every normalized reading then vanishes.
No lower bound on the vacuum has been added.

Deleting marks preserves all the strip conditions.
As $C B/\kappa^K\ge1$, the same raw price covers every
subword. [Tariff](Tariff.lean) therefore gives the
following price for **centered** readings in a strip
with $m$ marks.

$$
 \exp(C\ell R_s^3)
 \left(\frac{CB}{\kappa^K}(1+U)\right)^m.
$$

[Pattern](Pattern.lean) joins strips by multiplying
prices. [Padding](Padding.lean) places a centered pattern
of $2n$ strips in the full period by putting equally many
empty strips on the left and right. Those extra strips
cost one. The bound holds at every sufficiently large
period for this fixed pattern, on every cofinal
ultrafilter of cutoffs.

## Changing both scalars in the comparison

[Dual](Dual.lean) also applies the recursion to a pair
of readings $F,G$ with different shifts $e,g$. Suppose
the raw differences on all subwords and the differences
$|e(p)-g(p)|$ are at most $\eta$. Suppose the raw $G$
readings and both shifts have modulus at most $M$.
The difference after $k$ steps is bounded by

$$
 \eta(1+2M)^k .
$$

Indeed the translated $G$ with $j$ remaining marks
costs at most $M(1+M)^j$. At a new mark the two
differences from the preceding step have coefficients
of modulus at most $1,M$. The shift difference adds
at most $\eta M(1+M)^j$. This proves the induction.
Here the two shifts are the respective raw singleton
readings, so they are covered by the subword comparison.

[Recentering](Recentering.lean) obtains the needed $M$
from the **second** conclusion of
[`word_bounds`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L1205-L1212) on the
finite union of reflection orbits. Its uniform bound
$K'$ for the trajectory can depend on the period.
For target error $\xi>0$ take $M=K'+1$ and use
`MassComparison` with tolerance
$\min(1,\xi/(1+2M)^k)$. This bounds the other raw
readings too. The derivative order is the maximum
of the two orders, chosen before the period and
tolerance. This proves `recenter_both` with both
actual means, even if the original $z_D,z_R$ have
no relation beyond the given comparison.

## Returning to the selection

Fix one ordered word. Its tests are compact and pairwise
disjoint. [`all_labels`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4a2f75e998af1818dc1276888340c5335659de5f/n1/research/mass_gap_d01_residual_plus_transfer_20261230/Comparison.lean#L50)
gives a difference tending to zero as $N\to\infty$
at each late period, now for these tests and labels.
For a [selection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean#L39-L51)
$(p,c,S)$, work at period $p(i)$ and choose an
ultrafilter finer than the image of the cofinal
filter under $c$. Strict increase makes it cofinal
in the original cutoff. The inner limit of the
trajectory exists along $c$ on the required tail.
Uniqueness identifies it with the centered massless
limit just bounded. Only now take $i\to\infty$.

[Selection](Selection.lean) and [Period](Period.lean)
therefore give `Pattern.estimate` for the selected
Schwinger value of that word. In the operator argument
this step is repeated for each fixed finite power
**before** studying growth in the power. There is no
joint cutoff, period and power limit.
