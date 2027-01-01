# What the mass comparison buys

The [original comparison B7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean)
is a statement for prescribed finite sets of generating labels,
a bounded length and supports in a fixed compact ball with positive
pairwise separation. Its derivative order can depend on these
choices. It applies at all sufficiently large periods for these
tests. The cutoff then tends to infinity at each such period.

## Fixed words

[AgreesAtZero](Transfer.lean) asks for a spanning generator set
at zero and B7 with the **actual ordered means on both sides**.
[Generator comparison](Comparison.lean) normalizes any one fixed
separated word, including the case of a vanishing normalization.
[Finite multilinearity](Matched.lean) extends this to all labels.

For any fixed finite family of upper words, [fixed_family](ZeroPeriod.lean)
therefore proves eventual nonnegative-real approximation of the
zero-mass centered form, reflected by the original $D.\theta$.
The threshold on the period is allowed to depend on the family.
Given contact comparison between ordinary and ordered fields
at zero, [zero_time](ZeroTime.lean) proves the time Gram result
for any ordinary selected limit at zero. The selected indices
are arbitrary subject to the selection hypotheses.

## Shared indices and values

[Together](Together.lean) first selects $p,c$ using the positive
sea. For **every** zero-mass representative satisfying
`AgreesAtZero`, [Shares](Shared.lean) identifies its inner
readings with the same box limits for every fixed separated
probe. The common outer limit is unchanged. Every ordinary
representative with the corresponding `Near` estimate then has
a selection with exactly these indices and this functional.
Including another such representative needs no new subsequence.

## A stronger fixed-period conclusion

[PeriodAgreement](NearForm.lean) first chooses a common tail
of periods. At each of these periods it compares every strict
pair in that box for every margin and axis. It takes account of
the possibly different adjoint and scalar in $D_0$.
[period_transfer](ZeroPeriod.lean) then gives
[ReflectionPositiveO](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/054078e2c41532315882e23cc7970c1adfa3d2df/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean)
for $D_0$ itself.

There is a genuine quantifier change here. Errors of the form
$\mathbf1_{\{k>i\}}+2^{-N}$ tend to zero in the required inner
limit at all sufficiently large periods for each fixed finite
family of indices $k$. Every fixed period $i$ still fails at
$k=i+1$. This abstract example diagnoses a logical implication.
It gives no evidence about failure of the physical estimate.
