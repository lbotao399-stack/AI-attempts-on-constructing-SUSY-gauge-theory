# Which estimates survive a change of scalar

This concerns question 4 of
[the comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8210494141).
Compare [the leaf questions note, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/leaf_questions_20261230/README.md#L29-L63),
[Translations, §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/overlap_adjoint_20261205/overlap_schedule_translations_dec26.md)
and [Limits, (6)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md).
Here the assumptions are phrased on the actual scalar
functionals used in the lattice definitions. In
particular we do not assume that one is obtained by
averaging the other.

## Ordered products and the vacuum

Write $W_z(w)$ for [`wordVal`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L679-L680)
with $z$ subtracted at each mark. Changing $z$ to $z+e$
gives a recurrence. Let $F(u,t)$ use $z$ on the prefix
$u$ and $z+e$ on the suffix $t$. Then

$$
  F(u,p::t)=F(u{+}{+}[p],t)-e(p)F(u,t).
$$

[Mixed](Mixed.lean) verifies this identity before
applying any norm bound. Only a scalar is extracted.
The undeleted marks keep their original order even
when two marks coincide. The empty subword is included.
[The normalized integral](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L184-L185)
is division in $\mathbb C$ with Lean's convention for
zero denominator. If the vacuum vanishes, *every*
word value vanishes, including the empty one. Thus on
that branch we need no identity between scalar choices.
This is why the hypotheses in [Change](Change.lean)
and [Bulk](Bulk.lean) can be restricted to nonzero
vacua. This convention proves no physical nonvanishing
result.

## B7 and exact means

In [B7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L805-L808) take the positive
subtraction [tied to the massless one](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Scalar.lean#L132-L137).
Let $e(p)$ be the massless one-point reading with the
chosen subtraction. Adding $e$ to each subtraction
makes both exact means wherever their expectation
requires the identity. [`ScalarCentred`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Scalar.lean#L29-L31)
bounds $e$ on normalized local tests uniformly at
late periods and cutoffs. Take a finite maximum for
the finite label set.

For $|w|\le k$ with $|e(p)|\le K$, the difference of
the two translated readings is bounded by
$(1+K)^k$ times the largest difference over the ordered
subwords. Those subwords are again admissible after
taking the larger of the required derivative orders.
Use tolerance $\eta/(1+K)^k$ in the original comparison.
The same argument with $-e$ gives the converse. See
[Ordered](Ordered.lean) and [`centered_iff`](Centered.lean).
The new B7 retains the cutoff uniform over all the
allowed words at the given period and tolerance.

[Normalize](Normalize.lean) and
[Comparison](Comparison.lean) pass to any fixed
separated word by scaling the tests and expanding
labels in a spanning set. Under the agreement of the
zero-mass coefficients, [Words](Words.lean) obtains
an actual zero cutoff limit of the difference for
each sufficiently large period. The selected moving
coefficient argument uses this property on a finite
basis.

## B6 and many fields

Here the length has no fixed upper bound independent
of the volume. Use two scalars with the same raw map
and the same generating labels. Assume `Grid`,
complex linearity in the test for both scalars,
[`ScalarTranslation`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Shift.lean#L20-L23)
for both on the $a_0\mathbb Z^4$ grid and
`ScalarCentred` for both. [`scalar_invariance`](Volume.lean)
transports [`FilledCells`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L823-L826)
and [`ManyFields`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Chessboard.lean#L33-L36) in
both directions.

**From a ball to one large test.** Put $d=\mathrm{side}(i)$.
On a ball of radius $2a_0$, subtraction of the two
one-point bounds controls their scalar difference
$E_V$ on unit tests if the vacuum is nonzero. Use
$E_V=0$ on the zero branch when necessary. To extend
to any interior unit test, form a partition in one
coordinate from $h(y+1)-h(y)$, where $h$ is the smooth
transition from zero to one. Its integer translates
telescope. Take the product in four coordinates at
spacing $a_0$. For large $d$ at most
$(6/a_0)^4 d^4$ pieces suffice. See
[Tiles](Tiles.lean) and [Window](Window.lean).

Each piece retains the original support restriction.
Return it to the ball by the corresponding grid
translation. The derivative cost is bounded by
[the product rule](Cut.lean) with a constant depending
only on $a_0$ and the finitely many orders. For a
fixed period and interior margin there are finitely
many translations to check. The cutoff can be chosen
before the profile. [Assemble](Assemble.lean),
[LocalPrice](LocalPrice.lean) and [Tiled](Tiled.lean)
give $|E_V(f)|\le Ld^4$ for each such unit test.
For a given margin $\delta>0$ request the
translation identities at $\min(\delta,1)$ instead.
The original supports still qualify, and $d\ge4a_0+2$
puts the returned pieces inside that margin for **all**
$\delta$. This order of quantifiers is checked in
[Volume](Volume.lean).

**From one test to a whole word.** For each occurrence
choose a normalized test $g_p$ on its support. For
each label $V$ combine those with this label into
one test, multiplying each by the phase
$|E_V(g_p)|/E_V(g_p)$ when nonzero. Positive
separation makes the supports disjoint. At any point
the derivatives of at most one summand can contribute,
so the result is still a unit test. Linearity and the
one-test bound give

$$
 \sum_{p\in w}|E_{V_p}(g_p)|\le |\mathcal A|L d^4
$$

for labels in $\mathcal A$. See
[Pasting](Pasting.lean) and [Phases](Phases.lean).
This estimate avoids a factor proportional to the
number of insertions in the exponent.

**Ordered deletion.** Suppose a subword $s$ has bound
$\eta\prod_{p\in s} b_p$ and $|e(p)|\le t_p b_p$.
The recurrence gives
$\eta\prod_{p\in w}(b_p+|e(p)|)$, hence at most
$\eta\exp(\sum_p t_p)\prod_{p\in w}b_p$.
[Prices](Prices.lean) proves this with no division
by $b_p$.

* For filled cells use $b_p=1$. Deleting marks keeps
  the cell constraints, including the multiset
  condition on the allocation. For cell side $\ell$
  and $d=2H\ell$ the extra cost is absorbed into the
  base $K\exp(|\mathcal A|L\ell^4)$ raised to
  $(2H)^4$. The bound is simultaneous over words.
  See [Delete](Delete.lean) and [Filled](Filled.lean).
* For many fields normalize by the supremum of the
  unweighted derivative seminorms up to the enlarged
  order. The zero case contributes no drift. Use a
  factor $b_p$ at least as large as this supremum and
  as the original per-field bound in absolute value.
  One may enlarge $C,r$ while keeping the **same**
  power $K$ of $1/\varepsilon$. Take the cutoff for
  the finitely many subwords of the word under
  consideration. This cutoff may depend on the word.
  See [Factors](Factors.lean) and [Many](Many.lean).

[CommonBounds](CommonBounds.lean) combines these
changes with the [reflection argument](reflection.md).
Transporting these estimates still requires estimates
in one convention, as well as the specified translation
and local scalar control.
