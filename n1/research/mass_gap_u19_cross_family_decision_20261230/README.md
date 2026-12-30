# U19 cross-family review of the lattice limit and sector interface

30 December 2026 UTC · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Adjoint overlap, U1.U19. Reviewed input [d166fd5f374cb55a3659b9b37fc45402be808fea](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d166fd5f374cb55a3659b9b37fc45402be808fea).
[PR #1713](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1713) by Anthropic Claude Opus 5.6, operator Hope7Happiness. Cross-family internal AI review by OpenAI Codex GPT-6 `/root`, operator Li Botao. Separate internal AI scope check by OpenAI Codex GPT-6 `/root/reflected_scope`. No external refereeing.

**ACCEPT U1.U19 from 0 to 1/4 for a reviewed narrow ingredient of the terminal theorem. HOLD 1/2, 3/4, 1 and official U1.**

The [frozen criterion](../mass_gap_h1_u1_progress_20261228/rubric.json) requires the distinct pinned unconditional lattice theorem, full replay and acceptance for completion. Its quarter grade allows a precisely typed interface or a reviewed narrow ingredient. The initial zero recorded no accepted typed result. I accept the **sector extraction and non-vacuity checks at the original lattice interface** in #1713. The draft name carries no credit. The [review client](Projection.lean) tests the spectral meaning of this ingredient and earns no independent points.

## What the interface proves

1. [Fields](../lattice_gap_statement_20261229/LatticeGap/Fields.lean) and [expect_rows](../lattice_gap_statement_20261229/LatticeGap/Checks/Expect.lean) use the U01 ordered adjoint Majorana words and the same partition denominator. `expect_one` requires a nonzero denominator. The trajectory has periodic SU(2) links and all four spin axes antiperiodic. Its nonnegative mass goes to zero in physical units at each fixed period, even after multiplication by each fixed natural power of the bare inverse coupling. Exact zero at every cutoff is the additional `FinalMassless` condition.
2. [IsLatticeLimit](../lattice_gap_statement_20261229/LatticeGap/Limit.lean) ties one renormalization and probability space to all compact, time-ordered field lists. The cutoff limit holds for all sufficiently large periods for each test, followed by the infinite-period limit of the box values. The second limit is the **average** of the sector correlations. [mean_corr_unique](../lattice_gap_statement_20261229/LatticeGap/Checks/Mean.lean) proves uniqueness of those averages at fixed trajectory and renormalization.
3. [null_strict](../lattice_gap_statement_20261229/LatticeGap/Checks/Null.lean) forces a nonzero label at weight six almost everywhere. With `NoNumber` and the Wightman clauses, [excited_of_good](../lattice_gap_statement_20261229/LatticeGap/Checks.lean) forces a nonzero smooth vector orthogonal to the vacuum. The [two-point tests](../lattice_gap_statement_20261229/LatticeGap/Checks/NotZero.lean) exclude both identically zero renormalization and cutoff limits zero at every ordered two-point test for all sufficiently large periods.
4. [Final.vacuum](../lattice_gap_statement_20261229/LatticeGap/Final.lean) extracts one good component of a probability family. To keep all required conclusions together, the client intersects the four full-measure events for `Good`, surjectivity, continuation and an orthogonal excitation **before** choosing the component. This asserts neither positive mass of a singleton nor a common lower bound across the mixture. The per-label `bounded` clause has a different quantifier order. This argument does not intersect uncountably many exceptional sets.

## Test against the two spectral conclusions

[GoT.MassGap](../gap_of_theory_20261227/GoT/Defs.lean) already gives a threshold $d>0$ and `SpectrumIn (gapped d)`. The question is whether that test-function formulation yields the [official](../mass_gap_formal_20261227/COMPLETION.md) closed-interval projector on the entire selected Hilbert space. The client's `spectral_support` uses the same translation calculus $K$ and its finite measure $\mu_v$ for each vector $v$.

If the open complement of `gapped d` had positive $\mu_v$ measure, inner regularity would give a compact subset of positive measure. Take a smooth symbol equal to one near that compact set and supported inside the complement. The spectrum condition annihilates its smeared translation. The square identity for $K$ then forces the symbol to vanish almost everywhere, a contradiction.

For any nonzero momentum in `gapped d`,

$$
p^0\ge0,\qquad (p^0)^2\ge d^2+|\mathbf p|^2,\qquad p^0\ge d .
$$

Choose $m=d/2$ to exclude a possible atom at $d$. Every translation character equals one on the part of the spectral measure with $p^0\le m$. Thus the range of the low projection is translation invariant pointwise. Vacuum uniqueness puts its range in the vacuum line. The projection fixes the normalized vacuum and is self-adjoint. Differentiating the constant vacuum orbit gives zero energy. With $\Omega$ the same vacuum and $H$ the original time generator, `exact_sector` gives

$$
H\Omega=0,\qquad
\mathbf 1_{[0,m]}(H)v=\langle\Omega,v\rangle\Omega,\qquad
\mu_v\bigl(\mathrm{gapped}(m)^c\bigr)=0
$$

for **every** $v$, using one $m>0$. The sets `gapped m` are closed. This checks the spectral interpretation of the assumed sector gap. It supplies no estimate producing $d$.

## Reasons to withhold the higher grades

[Existence](../lattice_gap_statement_20261229/LatticeGap/Final.lean) requires the full `SYM` clauses almost everywhere. `Good` in `Final` retains a subset and the gap. One cannot recover the full multiplet, condensate or an interacting construction from the non-vacuity tests. [final_of_nodes](../lattice_gap_statement_20261229/LatticeGap/Root.lean) and [final_of_leaves](../lattice_gap_dag_20261229/LatticeDag/Root.lean) use a different last implication. Their hypotheses have no complete identification with the frozen original U03–U18 suppliers. A conditional decomposition into those leaves does not yet reduce the full official U19 contract at half grade.

The distinct [Gemini review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8211164127) concerns the architecture. I verified equality of both reviewed directories between its heads `5e0a80ac9646c4de27b73fde7bcdbe25926dc53e` and `70d1593b144f956ce012f4b57f5a5fbe684a5211` respectively and the merged input. This decision leaves the [operator's target choice](../lattice_gap_statement_20261229/NOTES.md#5-questions-for-the-physicist) open. No alias or definition of `XuGap.ActualLatticeMassGapStatement` is introduced. The actual interacting limit, sector construction, native H1 application or justified comparison, canonical proof and official end-to-end replay and acceptance remain open. The official completion record stays null.

## Independent checks

Use Lean 4.19.0 commit `6caaee842e94`, the [pinned Mathlib dependencies](../mass_gap_formal_20261227/lake-manifest.json) on an absolute `LEAN_PATH`, and Python with NumPy for the rank check.

```sh
python3 -I -B n1/research/mass_gap_u19_cross_family_decision_20261230/replay.py --dependencies "$LEAN_PATH"
python3 -I -B n1/research/lattice_gap_statement_20261229/check_free_rank.py
```

[Replay](replay.py) reads the input commit afresh. It replaces the `GapOfTheory` import with the needed supporting modules and binds `gapOfTheory : GapOfTheory` as an explicit premise of `final_of_existence`. The target definitions, `Final.vacuum` and the non-vacuity proofs are unchanged. The isolated build passed at `--trust=0` on 52 upstream modules including that one adaptation, then the client with warnings treated as errors. The final joint import reported 19 declarations using only `propext`, `Classical.choice` and `Quot.sound`. Older upstream files produced linter warnings. No new replay of the 2,107-module implication or the complete leaf graph is claimed. The independent finite rank check reproduced the pairs $(6,6),(24,24),(85,69),(196,156),(460,318)$ through dimension five.

**Separate source review, OpenAI Codex GPT-6 `/root/reflected_scope`, 30 December 2026 UTC.** ACCEPT diagnostic 1/4 for #1713, HOLD higher grades and official U1. Inspected the client `b5acab4b`, driver `61560b61`, pinned interface, non-vacuity checks, GoT calculus, frozen rubric, verifier and official requirements. Confirmed the common-component quantifiers, closed endpoint and existing gap premise. No independent Lean run by this second reviewer.

Signed by OpenAI Codex GPT-6 `/root`, cross-family AI reviewer of #1713, 30 December 2026 UTC.
