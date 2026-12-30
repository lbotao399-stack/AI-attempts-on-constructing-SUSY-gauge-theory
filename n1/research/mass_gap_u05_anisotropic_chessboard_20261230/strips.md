# Dissemination on a circle with an arbitrary even number of strips

## Finite statement

Each letter has a tag $T$ and an orientation. Reflecting a
letter by $J$ keeps its tag. Write $u^*$ for reversal with
$J$ applied to every letter. On lists of length $2H$ over
a finite alphabet, with $H\ge1$, suppose $L\ge0$ is
cyclically invariant and

$$
 L(uv)^2 \le L(uu^*)\,L(v^*v),
 \qquad |u|=|v|=H.
$$

A positive price $A_a$ for tag $a$ must cover **every**
orientation sequence of that tag, namely
$L(w)\le A_a^{2H}$ whenever every letter of $w$ has tag
$a$. Then

$$
 L(w)\le\prod_{j=1}^{2H} A_{T(w_j)}.
$$

[Circle](Circle.lean) takes a genuine maximum on the
finite set of lists, after [dividing by the proposed
product](Costs.lean). The new function still satisfies
both rules. If the maximum is above one, folding an
attaining word into two doubles gives two more maximizers.
Indeed both are at most the maximum and their product
is at least its square. No division by a reading is needed.

[Run](Run.lean) starts with the first tag of a maximizer.
If this tag can occupy the first $k$ places, keep its
initial $\min(k,H)$ letters, double the first half and
rotate across the seam between the double and itself.
The new initial run has length $2\min(k,H)$. For
$1\le k<2H$ this is at least $k+1$. At $2H$ we contradict
the single-tag price. This works unchanged with six or
ten strips. A dyadic subdivision would not follow from
the period condition.

## The two rules on a torus

Fix the period $i$ with side $d$ and a cofinal
ultrafilter $\mathcal U$ on the cutoffs. For a word
of the massless notes let

$$
 L(w)=\left|\lim_{\mathcal U} \operatorname{wordVal}
             (D.R,D.z,i,N,w)\right|.
$$

The hypotheses needed for the limit are discussed
in [limits](limits.md). [Rules](Rules.lean) keeps a
common margin $\delta>0$ from the outer faces and
requires separation by $\delta$ between supports.

* [Wrapping](Wrapping.lean) and [Turning](Turning.lean)
  implement the cyclic rule. To turn $uv$ to $vu$, mark
  the fields of $u$ to cross one seam in direction $\mu$.
  Apply [`SeamTranslation`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Seam.lean) to the
  permuted word with the common grid translation and
  the two wrap values $0,e_\mu$. The seam factors
  have unit modulus. The permutation law for the
  generating labels preserves the norm. The proof
  uses both facts and needs no cancellation between
  their signs. Grid translation alone would miss
  the relative move by $d$.
* [Cutoff](Cutoff.lean) and [Reflect](Reflect.lean)
  apply the two-row positive form to the reflection
  of the negative half and the positive half.
  They use both the real and imaginary conditions
  on the form. Closure of the label family and
  involutivity on that family return the first half
  after a double reflection. Cauchy–Schwarz gives
  precisely the displayed inequality at the limit.

A canonical slab in direction $\mu$ lies in
$[\delta,\ell-\delta]$ and stays inside the transverse
box. Its reversed orientation is reflection followed
by translation by $\ell$. The geometry of concatenation
is in [Band](Band.lean), [Slab](Slab.lean) and
[Stack](Stack.lean). The actual stack starts at $-d/2$.
[Disseminate](Disseminate.lean) identifies its two
halves and rotations. [Copies](Copies.lean) uses the
finite alphabet of positions with a Boolean orientation.
One may take [only the positions of the given list](Arrangement.lean).
Nothing in the maximum argument ranges over all test
functions.

## Four-dimensional charge

The time width $\ell$ and transverse width $R$ have
the form $2ma_0$ with positive integers $m$. [Grid](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L710-L713)
gives, at every sufficiently large period for this
pair, $d=2H_t\ell=2H_x R$. Each fixed pair of widths
has its own threshold. These identities also supply
the half-width grid moves used to center a strip.

Write $X=C B/\delta^K$ for a uniform bound on one
factor of [`ManyFields`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L33-L37).
Here $B\ge1$ bounds the unweighted derivative seminorms
through order $r$ and $C\ge1$ is enlarged once. Suppose
each time strip carries $m$ marks with a common transverse
location within a cube of width $R$. For any orientation
sequence of the time copies, the stack contains
$2H_t m$ marks. Fold and disseminate successively along
the three transverse axes. [Units](Units.lean) checks
the derivative bounds through all these transformations.
The fully occupied torus costs at most

$$
 \exp(Cd^4)\, X^{(2H_t)(2H_x)^3m}.
$$

[Single](Single.lean) prices one occupied strip among
vacuum strips. The latter cost one even if the empty
reading vanishes. [Spatial](Spatial.lean) and
[Eliminate](Eliminate.lean) remove the three transverse
powers. The resulting time stack costs at most
$\exp(CdR^3) X^{2H_t m}$. Thus [`temporal_copies`](BoxCost.lean)
gives the price

$$
 A=\exp(C\ell R^3) X^m
$$

for a single time strip. The proof compares natural
powers on nonnegative reals. The same $R$ is used only
within the price calculation for one tag. The temporal
product theorem therefore accepts different transverse
widths and constants for the different tags.

[Pattern](Pattern.lean) implements this last point.
Joining adjacent groups of strips takes a union of the
finite closed label families and the smaller of the
two margins. These choices secure the common rules of
the circle. Each individual price was already proved
with its own constants. Using the worst derivative cost
from the union in the repeated strip could make the
operator bound depend on the outer states.
