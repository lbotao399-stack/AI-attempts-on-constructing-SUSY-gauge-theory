# One cutoff sequence and one period sequence for all ordered insertions

**C1 for the proposed lattice statement.** [CommonStatement.lean](CommonStatement.lean)
proves `XuGap.CommonOS.compactness : LatticeGap.Compactness` for the
[declarations at e5e3f633](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Nodes.lean#L102-L114).
The hypothesis is the stated `Bounds R` on the actual normalized, centered
finite correlations. At every arity this yields convergence on **all**
time ordered compactly supported Schwartz tests and all classical
quotient labels. The choice of cutoffs works across periods. The cutoff
limit is taken first.

[CommonSplit.lean](CommonSplit.lean) also proves the version discussed
in [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8200706409). This formulation
allows the bound and the Schwartz order to grow with the period before
passing to the cutoff limit.

[CommonTail](CommonTail.lean) and [CommonLate](CommonLate.lean) supply
the [requested later onset](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1741#issuecomment-8202836772).
The first bound can now begin at a period depending on the tuple,
ball and separation. The second bound only applies to cutoff readings
that exist. Both hold on tails, with separate constants and orders.

| Lean theorem in `XuGap.CommonOS` | Input | Output |
|---|---|---|
| `choose_cutoffs` | `FixedBounds R` | One strictly increasing cutoff sequence and all its limits at every period |
| `choose_periods` | Those limits and `LimitBounds Y` | A single strictly increasing period sequence with convergence on all ordered insertions |
| `compactness_split` | Fixed-period bounds, plus the second estimate whenever the first limits exist | `Nonempty (LatticeGap.Selection R)` |
| `choose_late` | `LateBounds R` | One cutoff sequence giving convergence on each support cell at all sufficiently large periods for the chosen labels |
| `compactness_late` | `LateBounds R` plus `ReadingBounds R c` on any sequence supplying `LateLimits R c` | `Nonempty (LatticeGap.Selection R)` |
| `compactness` | The draft's original `Bounds R`, allowing exceptional early periods | The original C1 implication, with exactly the weaker eventual period quantifier in `LimitIs` |

[Proof guide](proof.md) · [Reproduction and source boundary](replay.md) ·
[Input manifest](inputs.json) · [Pinned draft](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/README.md) ·
[Original countable result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/Map/CompactnessPart.lean) ·
[U05 selection](../mass_gap_u05_actual_common_OS_nonfree_20261229/OriginalU05CommonCountableSubsequence851.lean)

## What is used

- The [actual fields](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e5e3f633ede10d141c2f843d5be4eefb232c0679/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean), including finite covariant differences,
  the clover and spin factors, all derivative profiles, the renormalization
  map, subtraction of the regulator mean and the ordered product.
- The original U01 weighted-word continuity on the full link space. No
  positivity of a separate index class or pointwise division by a
  Pfaffian occurs.
- Compact support and the topology of the finite-dimensional jets,
  an algebraic spanning family for the quotient labels and the
  countable subsequence theorem from U05. No separability assumption
  on a putative continuum theory is needed.

## What remains

The proof uses bounds as premises. It supplies neither the fixed-period
estimate for a physical renormalization nor the volume-independent estimate
on its limits. In particular the general family `R` is held fixed throughout.
It also leaves identification of the limit, field domains, vacuum
decomposition, current and sector estimates, and the unconditional mass
gap open. No score, admission decision, or formal target is changed.

Research under [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) for XuGap U1.U05,
with the interface proposed in [#1713](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1713).
Li Botao, operator. OpenAI Codex GPT-6 /root, AI author of this package.
The draft declarations and its bounded-dimension proof are the work of
the #1713 authors. The pinned U01 and U05 modules retain their original authorship.
