# What is being proved

This is work on [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686)
for XuGap H1, the U1 construction and in particular U05. The input
is [fa3cc575c22a579d39aab5ec513fa9926e0292f7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fa3cc575c22a579d39aab5ec513fa9926e0292f7). The output directory is
`n1/research/mass_gap_u05_derivative_fields_20261231`.
The regulator is the original four-dimensional adjoint SU(2) overlap
family. Keep its trajectory, spin structure, order of limits, gauge
averages, Majorana normalization and prescription for subtracting
means. Neither a new weight nor a replacement probability measure
occurs in the proofs. The human operator is Li Botao and the AI author
is OpenAI Codex GPT-6 `/root`.

## Which statements are at stake

* [The labels](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L128-L147) are gauge-invariant
  polynomial expressions modulo classical identities. They still
  include total derivatives. Write $E_n$ for `Label.dim n`.
  The integer $n$ counts twice engineering dimension.
* [The lattice schedule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L65-L86) is linear in
  the label, has finite support in derivative words at each cutoff,
  and satisfies a dimension constraint and a power bound independent
  of the period. The tests below retain both constraints.
* [The derivative clause](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L144-L148) is a
  directional derivative in one slot at pairwise distinct Euclidean
  points. It must hold in every slot and for every label. The
  [field equations](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/FieldNodes.lean#L243-L249) here mean the
  lower bound on the **dimension** of the null space at every level.
  This does not identify a particular interacting null polynomial.
* The original prescription in
  [the note on total derivatives](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/overlap_adjoint_20261205/overlap_schedule_derivatives_dec26.md#L374-L401)
  applies a minus derivative to the test in each appropriate slot.
  We implement that operation on the ordinary profiles. The passage
  back to labels is a separate problem. We do not assume the
  decomposition in equation (2) of that note or its contact identities.

The exact reduction uses
[the open list](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/README.md)
and [the construction before limit theories](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_dag_20261229/LatticeDag/Split/Root.lean#L59-L86).
The [noncircularity rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_open_20261230/README.md#L43-L44)
matters here. Neither the short-distance frame nor field equations
deduced from it are used to construct derivatives. The combination
of a point derivative and a smooth kernel is used in one direction
of an equivalence. In the other direction the assumption is on
lattice readings alone, with the other prerequisites for realizing
the kernels kept explicit.

## How to attack the remaining estimate

For one level, first fix the actual ordered fields and a selection.
Use the basis profiles of $E_{n+2}$, and add one column of negative
test derivatives for a basis vector of $E_n$. At every size through
$\dim E_{n+2}+1$, show that the new minors tend to zero whenever
the ordinary ones do. This is [`TestMinors`](Leaves.lean#L70). It suffices for the
derivative leaf. Without an a priori rank, checking just the largest
size misses some failures. A signed linear dependence with a unit
residual refutes all choices of the derivative at that selection.

For a joint choice before selections, specify the ambient submodule,
prove [`Windows`](ProfileTests.lean#L80) and its symmetries, then test the two sizes in
[`Data`](ProfileTests.lean#L173). Even a complete ordinary schedule can lose rank on a
particular selection. [`Retains`](Survival.lean#L43) isolates exactly that extra test.
The analytic estimates must hold for all required words, spectators
and levels. No list of simulated cutoffs proves them.

This directory changes no common definition, open-leaf inventory,
rubric, grade or assessment snapshot. A proof of one of these remaining
estimates would still need review in the context of the same choices
of coupling, labels and periods as the other leaves.
