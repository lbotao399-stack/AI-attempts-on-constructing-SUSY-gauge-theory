# One pair of subsequences and the small-torus insertion

There are two separate questions about the periodic
functional $P$ at zero mass. Here $A$ denotes the
ordinary functional and $A_0$ the ordinary functional
with the mass set to zero. The arguments respect
[the definitions of the small-torus fields and pair](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean#L271-L294).

## Simultaneous extraction

Given the ordinary `BoundsSplit.Leaves` and the
[periodic bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Xi.lean#L150-L154),
[`common_limits`](Limits.lean) gives, for **each**
selection $s$, strictly increasing $q,e$ with
[`Converges X s q e`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Xi.lean#L127-L129).
The same $s.p\circ q$ and $s.c\circ e$ work for every
separated word of $A$ and $P$. The cutoff subsequence
does not depend on the period. No energy premise is
needed in this step.

1. Work first on products of fixed compact supports.
   The bound has the form
   $C\prod_j p(f_j)$ for one finite supremum of
   Schwartz seminorms. Its order of quantifiers is
   “eventually in $i$, for every tuple, eventually
   in $N$”. In [Scale](Scale.lean) and
   [UnitBounds](UnitBounds.lean) obtain this bound for
   $A$ by exact rescaling, treating a zero size
   separately. For $P$ use the given bound.
2. For each compact set use a countable family dense
   in the space of tests **supported in that set**.
   Apply the common diagonal theorem to the sample
   tuples, retaining limits where there is an eventual
   bound. Extend one slot at a time by the Cauchy
   criterion. Given an error budget choose one
   approximant in the finite seminorm first. Apply the
   eventual bound to the fixed difference and then
   increase the cutoff. No cutoff uniform over all
   profiles is used. See [Pointwise](Pointwise.lean).
3. [Diagonal](Diagonal.lean) first includes every
   period index in the countable family for the
   cutoff extraction. Take row limits where they
   exist. On late periods these satisfy the same
   bound and the subtraction identity in each
   slot. Apply the construction again, this time
   to the row limits. Values assigned to earlier
   unconstrained rows have no effect.
4. [Neighborhoods](Neighborhoods.lean) and
   [Regions](Regions.lean) give a countable family
   of compact enlargements cofinal inside open
   neighborhoods. For a fixed arity shrink the
   neighborhoods together so that each ordered pair
   of supports remains inside the open separation
   relation. In the periodic window $|x_\mu|<d$,
   $|y_\mu|<d$, a collision $x=y+dm$ requires
   $m_\mu\in\{-1,0,1\}$ in every direction. Thus
   finitely many shifts give the full open condition
   there. [Distances](Distances.lean),
   [Admissible](Admissible.lean) and
   [WordLimit](WordLimit.lean) check the passage back
   to the definitions on lists.
5. A countable spanning family lets one thin the
   generating set to a countable spanning subset of
   the **allowed** generators. Include all finite
   tuples, then extend by linearity slot by slot.
   Extract for $A$ first and for $P$ on the resulting
   subsequences. Both iterated limits survive further
   thinning. See [Simultaneous](Simultaneous.lean)
   and [Combined](Combined.lean).

This proves `PeriodicLimits`. It leaves the input
`PeriodicBound` and the local identities for the limit
as hypotheses.

## Carrying the pair

[`carried_of_words`](Carried.lean) uses ordinary
comparison, `LatticeFacts`, `ClosedLeaves`, `Chosen`,
`FreeLimit`, `SeparatedWords` and
[`NullInP`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Xi.lean#L188-L191). It gives
[`PlusCarried`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Xi.lean#L204-L207) independently
of the plus clause of `MassZero`.

Fix the energy-zero selection and the two further
subsequences satisfying `Converges` that are quantified
in this assertion. Take **any** $V$ with `PlusIn0`.
The pinned argument gives an ordinary separated
functional $\omega$. In [Kernel](Kernel.lean), readings
against all separated tails detect the limit label,
and the label map is injective on $T$ by the free rank
bound and [the low-weight computation](labels.md).
The periodic functional $\nu$ on the same limit labels
is obtained by null transport in arbitrary positions.

Use first-slot readings with arbitrary separated tails.
By ordinary comparison their $A_0$ limits on fixed
labels are the $\omega$ readings. By `PlusIn0` the
bare insertion has the readings of $V$ in that limit.
The recovery argument of [Readings](Readings.lean)
therefore gives exact solutions $x_t$ at zero mass
eventually, converging to $y\in T$ with
$\mathrm{read}(y)=\mathrm{read}(V)$. Equality here is
in the ordinary limit label space. The input label $V$
itself may have higher weight.

The small torus uses the same coefficients as $A_0$.
[Cover](Cover.lean) replaces the two factors in its
ordered observable, one at a time, modulo the
two-sided null space, before applying the periodic
expectation. For each late $t$ this proves the exact
equality

$$
  X.\mathrm{pair}_t(f,g)
  =X.\mathrm{corr}_t\big[(x_t,f),(x_t,g)\big].
$$

For fixed basis labels in $T$ the entries of this
bilinear reading have iterated limits. A finite double
sum therefore allows $x_t$ to be replaced by $y$ with
a `Tiny` error. The $\nu$ readings of $(y,y)$ and
$(V,V)$ are equal by the identity of their limit
labels. [Pair](Pair.lean) concludes the required
small difference, leaving the order of the two fields
unchanged. This argument gives no lower bound for the
twisted pair itself.
