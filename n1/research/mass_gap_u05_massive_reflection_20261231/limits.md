# One selection for all separated readings

A choice of one cutoff for each period would not answer the
question. For fixed $i$, the cutoff tends to infinity first. The
second limit uses periods tending to infinity. Both subsequences
must serve all orders, labels and allowed test functions.

## The finite-volume information

[Native](Native.lean) fixes the grid, conventions, covariant
renormalization coefficients and label reflections. At sufficiently
large periods it requires the floor and the [pair tests](PairTest.lean)
on the actual, exactly centered fields. The other input is
`FilledMass`. For a finite alphabet, cell parameters, fixed maximum
length per cell and margin, one price $K\ge1$ and one derivative
order must work for the occupied grid. With $2H$ cells per axis
the bound is $K^{(2H)^4}$. The cutoff threshold at the given
period is common to all eligible filled words.

[Translation](GridMotion.lean) and [permutation](Permutation.lean)
let the [one-cell argument](Cell.lean) use the original mass.
Only two test words enter each application of Cauchy–Schwarz.
[The resulting bounds](WordBounds.lean) have two different
quantifier orders. After enlarging the alphabet by its finite
reflection orbits and normalizing the tests, they give
[TwoScales](TwoScales.lean). Fix an arity, the generator labels,
a support radius and a positive separation. Write $P_s(f)$ for
the product of the finitely many seminorm bounds, one supremum
per test slot. For some $A,s$ and all sufficiently large $i$,

* for every allowed $f$ and every $\eta>0$, eventually in $N$
  the bound is $A P_s(f)+\eta$,
* for some $C_i$, eventually in $N$ the bound is $C_i P_s(f)$
  simultaneously for all allowed $f$.

The second assertion controls passage from a dense set to all
tests at the fixed period. The first controls the resulting
limits with a bound independent of that period. [Normalization](Normalize.lean)
and [undoing the scale](Factor.lean) take account of zero
seminorms. A fixed-arity heat estimate alone would not provide
the occupied-grid input.

## The countable extraction

[OffDiagonal](Separated.lean) admits a common radius and positive
distance between every pair of supports. This is
[equivalent](Domain.lean) to the original compact disjoint-support
condition. There is no requirement that different slots can be
sorted in time. The construction uses a
[countable family of compact patches](Covers.lean) and finite
unions to fit each support while keeping different slots
[apart](Family.lean). The label span yields a
[countable generating subset](Generators.lean). Each normalized
ordered reading is [separately multilinear](OrderedArray.lean).

First choose the [cutoff map](Cutoffs.lean) $c$ and extend the
convergence on the support spaces at each eligible fixed period.
Then choose the [period map](Periods.lean) $p$. Both are strictly
increasing. [AllApart.limits](Joint.lean) identifies the inner
and outer readings for the same maps. In particular, restricting
to time-ordered probes recovers the time domain in the original
definition of a selection.

## Which contact estimate is needed

* To obtain a selection of an ordinary renormalization $R$,
  [Native.selection](CommonLimit.lean) only needs pointwise
  `Near` for every fixed separated word. The ordinary limit
  is the same one. The scalar used in the ordered limit is the
  actual ordered expectation.
* To obtain [FixedPeriodBound and LimitBound](ActualLimit.lean)
  directly at finite cutoff for $R$, [Price](ContactPrice.lean)
  asks for a uniform finite cost on normalized words. It compares
  the specified scalar $y$ with the exactly centered ordered
  reading. A constant cost suffices for those estimates.
  `ContactIsLowerN` is one sufficient input. A finite constant
  alone does not identify the limiting values.

The two-word tests suffice in this section. The full matrix
statement in [positivity](positivity.md) uses additional tests.
