# Choosing the two renormalizations together

The [single prescription](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Prescriptions.lean#L36-L51)
in the draft [#1905](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1905) is important here.
Its output is one map valid at every weight. In the
[slot criterion](slots.md) two such choices have to
agree in a specified way at the first weight. Independent
existence statements need not preserve that agreement.

Use coefficient families `Fam` as in
[OneMap](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/OneMap.lean). Write $R_n,S_n$ for
prescriptions at weight $n$ on the original and massless
trajectories. Let $Z,W$ be the respective null subspaces
of families. In this page $Z$ denotes a **subspace**,
distinct from the scalar normalization of the bilinear.
[`Coherence`](TwoMaps.lean) on either side requires

* stability of its null subspace under reflections and
  parity,
* covariance of each prescription on its own weight
  modulo that subspace, and
* the ability to represent each next prescription on
  older labels by the older one at the older weight,
  modulo that subspace.

## Keeping a prescribed base

Suppose a covariant family $M$ with the dimension and
size bounds has already been chosen at the first
weight. It can be defined on all labels. Only its
restriction to $T$ needs to agree modulo $Z$ with
$R_6$ there. Glue $R_n$ by the single-family result.
Use an equivariant projection $p$ onto $T$ and replace
the resulting map $A$ by

$$
  M p + A(1-p).
$$

The projection preserves every dimension cutoff because
it is the identity below the base and takes values in
the base. [Splice](Splice.lean) proves covariance, the
bounds, exact equality with $M$ on $T$, and membership
of the change in $Z$ on **every** label. In
[TwoMaps](TwoMaps.lean), `Glued` retains representation
of every $R_n$ with the correct dimension restriction,
membership in the span of the prescribed ranges plus
$Z$, and agreement with $R_6$ on $T$ modulo $Z$.
[Prescribe](Prescribe.lean) checks that for the actual
positive [`Prescriptions`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Prescriptions.lean#L36-L45)
and `ReflectedIntegral` this gives `OneMap.One`,
including the bilinear clause.

## Two ways to synchronize

Let $U$ be pointwise multiplication by a **real** array
$u_{iN}$. Reality makes this operation commute with
antilinear reflections. All comparisons below are on
$T$ alone.

1. **Modulo the first null subspace.** Assume $u$ bounded
   on the whole array and $R_6-U S_6\in Z$ pointwise
   on labels. Symmetrize $S_6$ modulo
   $W\cap U^{-1}(Z)$, where $U^{-1}(Z)$ means a
   preimage of subspaces. The second half of each
   covariance defect follows by subtracting the
   prescribed relation at the transformed label and
   applying the transformed relation at the original
   label. Thus if $M$ is the output, $M$ agrees with
   $S_6$ modulo $W$, and $UM$ agrees with $R_6$ modulo
   $Z$. Boundedness preserves the coefficient estimates
   for $UM$. Splice these two bases. The result has
   $A=U B$ exactly at **every** cutoff on $T$.
   See [ScaleMap](ScaleMap.lean),
   [JointMap](JointMap.lean) and `coupled_pair` in
   [Regulators](Regulators.lean).
2. **On late rows.** Instead assume $R_6=U S_6$ for all
   large $i$ and all sufficiently large $N$ depending
   on $i$, simultaneously on $T$ and all profile
   derivatives. Do both symmetry averages in step.
   Each parity or reflection mean preserves the exact
   relation on this tail. To implement this with
   [`exists_mean`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/OneMap.lean#L75), first impose
   covariance of the first member while retaining the
   existence of a partner. Then impose covariance of
   the partner. All further averages of the covariant
   first member fix it by involutivity.
   [DoubleMean](DoubleMean.lean) makes this argument
   for any relation stable under the simultaneous
   averages. [TailMean](TailMean.lean) instantiates it
   with the two separate bounds, the two separate
   agreements modulo their own null spaces, and
   the relation on the tail. Splicing gives the two
   output maps with the relation on the tail.
   No global bound on $u$ or inclusion relating $Z,W$
   is required by this construction.

[`late_pair`](Regulators.lean) uses the second route for
the reciprocal of $1-m$. It suffices to check the
weight-five remainder condition at the empty multi-index
of the **input** prescriptions on the tail. This follows
because all derivative coefficients and the lower
invariant remainder vanish at this weight. The conclusion
implies `ScaledTop` for data using the resulting pair.

The construction takes place before choosing the rest of
the physical estimates. Those estimates must hold for
the actual resulting maps, including the scalar convention
and the equality of the zero-mass coefficients in
[`Renorm`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Prescriptions.lean#L156-L167). The
construction does not transport arbitrary estimates
through a change of representatives.
