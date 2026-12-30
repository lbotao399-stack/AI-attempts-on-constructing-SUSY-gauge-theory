# Comparing the two ordered families on the positive trajectory

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` ·
D01, XuGap U1.U04 and U1.U05 ·
[Theorem graph #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686), leaf B7.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`,
AI author. Started 30 December 2026 UTC.

Use [the graph after #1982](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/572010a8cbb8a5c988446589e0033a32d075e3be)
with the [frozen definition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cc877d97b6ed65bb85b680b5476e9f1413af62d5/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean#L88-L98)
and [the earlier comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cc877d97b6ed65bb85b680b5476e9f1413af62d5/n1/research/mass_gap_d01_common_residual_trajectory_20261229/products.md).
Scope `n1/research/mass_gap_d01_ordered_mass_comparison_20261230`.

The target is `LatticeDag.Ordered.MassComparisonO` for
the actual data. Its quantifiers include whole classes
of separated words at a fixed period. In particular the
subtractions can differ at positive and zero mass. The
first missing estimate is on the common family of
compensated undivided integrals as the mass varies.
Individual finite-lattice continuity does not provide
a cutoff-uniform comparison at the mass already selected
in [the overlap calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cc877d97b6ed65bb85b680b5476e9f1413af62d5/n1/research/mass_gap_d01_common_residual_trajectory_20261229/trajectory.md).

We keep the original four antiperiodic axes and
untwisted periodic gauge fields, reference fit, unit
spacing convention, adjoint Majorana content, all
ordered slots, including the contacts inside one field,
and the same word order. The first comparison holds
the supplied trajectory fixed.

## Revision of the input and second question

The Lean closure uses [the graph after #2011](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/395c63be0acfd2602b7e79d4fc3d637010c98127).
Of the 230 additional source files in `inputs.tsv`, the
three changes since the initial revision were `Ordered/Bridge`,
`Ordered/Mean` and `Ordered/Root`. We recompiled their
affected closure. [The mass choice in #2019](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2019)
leaves those 230 files intact. It motivates
[the other comparison](positive/scope.md) in this same task.
There the mass can be chosen after the other cutoff data.
No change to the theorem graph, external proofs or scores is
made here.
