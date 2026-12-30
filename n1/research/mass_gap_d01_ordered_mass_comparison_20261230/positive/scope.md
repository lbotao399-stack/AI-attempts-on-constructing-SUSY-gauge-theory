# A common strictly positive mass after the cutoffs are fixed

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
[Theorem graph 1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
`overlap-adjoint-20261205`, XuGap U1.U04, U1.U05, B7.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
30 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/00f2eb909b764a3efa70bda2b52fd41dfe5d26d7) after [#2019](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2019).
Working directory `n1/research/mass_gap_d01_ordered_mass_comparison_20261230/positive`.

The [change in the mass quantifier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/00f2eb909b764a3efa70bda2b52fd41dfe5d26d7/n1/research/lattice_gap_dag_20261229/LatticeDag/Checks/FreeMass.lean)
allows the mass to be chosen **after** the spacings,
periods, couplings and permitted cutoffs are given.
The first remaining question in this part of [B7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/00f2eb909b764a3efa70bda2b52fd41dfe5d26d7/n1/research/lattice_gap_dag_20261229/LatticeDag/Ordered/Bridge.lean)
is whether one can work with a single strictly positive
bare mass per cutoff. Finite-lattice continuity for one
word would leave both the suprema over tests and the
simultaneous choice for all periods unaccounted for.

The [prescribed-mass comparison](../README.md)
has separate conditions. The argument here does not
identify these smaller masses with those of #1628.
We keep the microscopic action and evaluate the original
observable, in the original order, at the actual new mass.
A final construction using this choice must verify all
other leaves on the same data.
