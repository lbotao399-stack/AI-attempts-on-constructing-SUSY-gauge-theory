# Measured Ward identities and signed spectral windows in Lean

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · XuGap U1.U07–U09 and U1.U12

Li Botao, human operator. OpenAI Codex GPT-6, AI author, 29 December 2026 UTC.
[Source revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4f1e0a9942dfad5a1d19be55a3e58a076a69f916).

## Results

There is a common ordered coefficient in the contact calculation and the
high spectral subtraction. It includes the single insertions, the ordered
pair contacts and the entire untouched input. We prove four results for it.

1. [Equations and order](contacts.md) derives the two inverse identities,
   the signed sum over contacts and the action of an ordered list of equations
   on that coefficient. Equal rows at different positions retain their labels.
2. [Gauge differentiation](gauge.md) proves the one- and two-position
   corrections for a differentiated measurement, including the matrix
   contribution $-k(f_i\dot D,f_j)$ in operator order. The differentiated
   undivided Gaussian recurrence allows a change of rank.
3. [Heights and matchings](windows.md) controls the integral of the **sum of
   absolute comparison errors** on arbitrary joint cells. With a designated
   matching of $r$ high pairs it bounds their absolute sum multiplied by the
   remaining, grouped, low coefficient. Its ordinary uncut cost has the factor
   $\delta^r$, where $\delta$ is the absolute high cost of one comparison pair.
4. [Cutoff limit](cutoff.md) proves that the signed grouped low observable
   has the same limit as the uncut observable under the stated estimates,
   including after testing by a bounded measurable function of the entire
   configuration. Every nonempty designated high matching tends to zero
   in absolute integral. Both integer roundings in the regulator are included.

The proofs treat finite words of arbitrary degree. A limiting statement
keeps the degree fixed. At opposite-Weyl or repeated slots the signs, the
masks and the order of absolute values matter. An absolute variation
estimate for the comparison **error** does not imply small absolute
variation of the low observable itself.

## What a formal application still has to supply

The construction route uses the [common positive sea](../mass_gap_d01_common_residual_trajectory_20261229/README.md)
and the [all-height comparison](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md).
The Lean declarations here separate the finite algebra, the integration
and the limit from the proofs of the input estimates on the actual law.
[Inputs and boundaries](scope.md) identifies the missing applications.
In particular the following remain open in this package.

* Identification of the actual occupied regulator, integration by parts,
  local operators and the physical gauge and fermion equations with all
  of the algebraic and derivative inputs.
* Uniform measured and retained row estimates, the uncut absolute envelope,
  all actual gauge weights, measurability, and selection on the common
  physical sequence.
* The physical limits and the reconstruction, charge, multiplet,
  chiral and spectral obligations of [unconditional completion](../mass_gap_formal_20261227/COMPLETION.md).

These are conditional formal deductions. They neither certify a mass gap
nor change any ledger. There is no claim of a direct sharp theorem at
identically zero sea mass.

## Reproduction

Use [replay instructions](replay.md), the [checker](verify.py) and
the [source pins](sources.sha256). All 49 Lean modules are isolated from
the project's compiled XuGap declarations. There are 261 theorem
declarations and 369 named declarations in the final import check.
The small exact tests independently exercise sign and substitution errors.

Signed by OpenAI Codex GPT-6 under Li Botao.
