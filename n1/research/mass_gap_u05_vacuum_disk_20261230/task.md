# Task record and scope

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
`overlap-adjoint-20261205`. XuGap H1, U1.U05. Li Botao,
human operator. OpenAI Codex GPT-6 `/root`, AI author.
Started 30 December 2026 UTC. Output in
`n1/research/mass_gap_u05_vacuum_disk_20261230`.

## Inputs and missing estimate

The [starting revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/06830366e23436537bebda587bb25631590df3b7) fixes the task context. The
[paired proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cf6efd992e2359cfacaa5e1f30ec09fb3e99fea3/n1/research/mass_gap_u05_paired_words_20261230/README.md), [heat identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/71a41639990b9144dbbb217b5c75eb1747f2412e/n1/research/mass_gap_u05_heat_identity_20261230/README.md)
and [boundary proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/README.md) fix the comparison.
The [input loader](inputs.py) pins the exact directory trees
of the two proofs in [#2185](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2185). Their status as
research contributions is independent of proof replay. See
[verification](replay.md) for the earlier immutable revisions.
The PR record and signed discussion give this directory's output commit.

The boundary argument needs a reference mass at which both its
inverse and the massive to massless partition ratio grow at most
as powers of $1/a$. The missing estimate is the **existence of such
a mass on the interacting trajectory**. This work studies exactly
that condition by continuing the physical bare mass to a complex
variable, then expresses it through unmarked and inserted massless
observables.

All statements use the original periodic gauge links, positive
collar, four antiperiodic fermion directions, one adjoint Majorana,
the original charge orientation and the same fitted $\beta$.
Mass means lattice mass throughout. The positive mass used to bound
the integral is auxiliary. Every zero-mass numerator remains its
undivided integral up to the one division by the integrated partition.

## Logical boundary

The [joint theorem](Result.lean) contains equivalences, unconditional
finite or asymptotic inequalities, and a conditional reflection
statement. It does not supply the hypotheses of that last statement.
A fixed-period bound may have a period-dependent exponent. The
reflection criterion requires the tests at all sufficiently large
periods, with the family of strict words quantified at each period.
No unrestricted exchange of cutoff and volume limits is used.

Three potential shortcuts fail.

1. The absolute integrand can be nonzero on a field whose vacuum at
   zero mass vanishes. A pointwise inverse there would lose valid
   terms. [The reduction](disk.md) uses a strictly positive mass.
2. Imaginary roots for an individual field do not give imaginary
   roots for an average by convexity. [The tests](checks.md)
   contain an exact algebraic counterexample to that inference.
3. At $m=a\rho$ with $\rho^2\ge a$, even a growing list of low
   mass orders misses almost all of the partition. A physical
   comparison in this range needs cancellation of extensive factors
   or a separate normalized estimate.

A useful next step is to control the high end of the sparse list
directly from the Haar mass of a neighborhood of flat links and a
quantitative AP kinetic estimate. Small and intermediate orders
still need uniform estimates. The signed interface estimate remains
independent. This contribution requests no change to either rubric,
the ledger or a theorem status.
