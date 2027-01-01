# Step 16. Exact Step 13(b) parameter schedules, countable label spans, and continuum derivative law

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package stacks on [#2377](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2377)
(`5de37650eb218e946bb06a6b52b68b6d1bfdc51e`, itself stacked on
[#2376](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2376),
[#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358),
and [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321),
in parallel with [#2394](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2394))
and was verified and packaged with Gemini on `pro5kvrdma5`/`pro5kvrdma3`.

## Result

This package discharges exact structural clauses for Step 13(b)
schedules, countable label spans, and the continuum derivative law
(`LabelLaws.derivative`) without altering the lattice law, field
ordering, parity blocks, or continuum target:

1. **Concrete Step 13(b) parameter schedules and countable label spans (`Step13Schedule`)**:
   [Step13Schedule.lean](TargetExactClauses/Step13Schedule.lean) builds an
   explicit triadic Step 13(b) witness (`d m = 2 * 3^m` via
   `triadicPeriod 1`, `M m n = 2^n` via `dyadicTiles`, and 1-loop
   asymptotically free coupling `step13Coupling`) compatible with
   `TargetProductPeriods.centered_grid`. `step13_centered_schedule` and
   `step13_concrete_choice` discharge all 6 `LatticeLimit` choice
   clauses (`cutoff`, `positive`, `spacing`, `coupling`, `period`,
   `blocks`), `periodic.periods`, `periodic.cells`, `Path`, and
   `CenteredRows`. In addition, `countable_of_countable_span`,
   `countable_of_finiteDimensional`, `countable_target_fields`, and
   `countable_of_graded_finiteDimensional` discharge
   `AverageInputs.countable` for countable, finite-dimensional, and
   graded finite-dimensional label spaces (including `Paper.Field → ℂ`).
2. **Schwartz finite-difference convergence (`SchwartzDifference`)**:
   [SchwartzDifference.lean](TargetExactClauses/SchwartzDifference.lean)
   uses a double fundamental theorem of calculus to prove quantitative
   `O(|t|)` convergence in every Schwartz seminorm (and finite seminorm
   suprema) of both the backward finite-difference quotient
   `(f(x - t • e) - f(x)) / t` (matching `OneSite.Difference`) and the
   central finite-difference quotient
   `(f(x - t • e) - f(x + t • e)) / (2t)` to `-∂_e f` as `t → 0`
   (`t ≠ 0`), together with compact-support containment
   (`tsupport_partialDeriv_subset`, `tsupport_backwardDiffQuot_subset`,
   `tsupport_centralDiffQuot_subset`).
3. **Smeared and pointwise continuum derivative law (`DerivativeLaw`)**:
   [DerivativeLaw.lean](TargetExactClauses/DerivativeLaw.lean) passes
   exact finite-lattice backward or central difference identities to
   smeared continuum derivative laws for double-indexed `ArrayForm`
   limits (`arrayForm_limit_derivative_of_backwardDiff`,
   `arrayForm_limit_derivative_of_centralDiff`), for
   `CompactDistributions` + `JointBudget`
   (`compactDistributions_derivative_of_backwardDiff`), and for
   single-sequence fixed-period cutoff limits matching
   `OneSite.Difference`
   (`singleSequence_limit_derivative_of_backwardDiff`). It then proves
   the du Bois-Reymond lemma
   (`eq_zero_of_integral_mul_schwartz_eq_zero`), local integration by
   parts (`hasDerivAt_of_smeared_derivative_open`), and pointwise
   `Deriv.IsDerivative` (`LabelLaws.derivative`) via
   `isDerivative_of_smeared_derivative`, including the lift from
   `ordered k` to all injective tuples via `Euclidean.smooth`,
   `Euclidean.even`, `Euclidean.odd`, and density of distinct-time
   configurations (`isDerivative_of_ordered_smeared_derivative`).

| Entry | What the proof gives |
| --- | --- |
| [step13_centered_schedule](TargetExactClauses/Step13Schedule.lean) / [step13_concrete_choice](TargetExactClauses/Step13Schedule.lean) | Explicit triadic Step 13(b) schedule (`d m = 2 * 3^m`, `M m n = 2^n`, `step13Coupling`) discharging all 6 `LatticeLimit` choice clauses, `periodic.periods`, `periodic.cells`, `Path`, and `CenteredRows` |
| [countable_of_countable_span](TargetExactClauses/Step13Schedule.lean) / [countable_of_finiteDimensional](TargetExactClauses/Step13Schedule.lean) / [countable_target_fields](TargetExactClauses/Step13Schedule.lean) / [countable_of_graded_finiteDimensional](TargetExactClauses/Step13Schedule.lean) | Discharge of `AverageInputs.countable` for countable, finite-dimensional, and graded finite-dimensional spans (including `Paper.Field → ℂ`) |
| [backwardDiffQuot_seminorm_bound](TargetExactClauses/SchwartzDifference.lean) / [centralDiffQuot_seminorm_bound](TargetExactClauses/SchwartzDifference.lean) | Quantitative `O(|t|)` double-FTC bound in every Schwartz seminorm for backward and central difference quotients around `-∂_e f` |
| [tendsto_backwardDiffQuot](TargetExactClauses/SchwartzDifference.lean) / [tendsto_centralDiffQuot](TargetExactClauses/SchwartzDifference.lean) / [tendsto_gauge_backwardDiffQuot](TargetExactClauses/SchwartzDifference.lean) / [tendsto_gauge_centralDiffQuot](TargetExactClauses/SchwartzDifference.lean) | Schwartz-topology and finite-seminorm-supremum convergence of backward and central difference quotients to `-∂_e f` |
| [arrayForm_limit_derivative_of_backwardDiff](TargetExactClauses/DerivativeLaw.lean) / [arrayForm_limit_derivative_of_centralDiff](TargetExactClauses/DerivativeLaw.lean) | Passage of finite-lattice backward/central difference identities to smeared continuum derivative laws for double-indexed `ArrayForm` limits under `UniformBound` |
| [compactDistributions_derivative_of_backwardDiff](TargetExactClauses/DerivativeLaw.lean) / [singleSequence_limit_derivative_of_backwardDiff](TargetExactClauses/DerivativeLaw.lean) | Direct specializations to `CompactDistributions` + `JointBudget` and single-sequence fixed-period cutoff limits matching `OneSite.Difference` |
| [eq_zero_of_integral_mul_schwartz_eq_zero](TargetExactClauses/DerivativeLaw.lean) / [hasDerivAt_of_smeared_derivative_open](TargetExactClauses/DerivativeLaw.lean) | Du Bois-Reymond lemma and local integration by parts on open subsets of `Fin k → Space` |
| [isDerivative_of_smeared_derivative](TargetExactClauses/DerivativeLaw.lean) / [isDerivative_of_ordered_smeared_derivative](TargetExactClauses/DerivativeLaw.lean) | Pointwise `Deriv.IsDerivative` (`LabelLaws.derivative`) from smeared derivative identities on injective sites or lifted from `ordered k` via `Euclidean.smooth`/`even`/`odd` |

See the [external client](Check.lean) for the exact 20 checked statements.

### Scope and limitations

This package proves **conditional** structural clauses for parts of
Step 13(b) and
[Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524).
It makes **no claim** of an unconditional construction, Step 16 completion,
completion of [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
mass gap, score change, or acceptance ledger update. In particular:

- The finite-lattice difference identity itself (from
  [#2349](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2349))
  and convergence of correlations (`CutoffLimits`/`CompactDistributions`
  and uniform bounds `UniformBound`/`JointBudget`) remain inputs to
  `DerivativeLaw`.
- The remaining analytic, Ward, symmetry, short-distance, and
  interaction clauses (`MarkedOrders`, `EvenComparison`, `MarkedTable`,
  `CenteredPoints`, `Euclidean`, `TargetLabels`, the remaining
  `LabelLaws`, `UpperFluxLaws`, and `ShortDistance`) remain open inputs.

## Reproduce

This package stacks on [#2377](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2377)
(`5de37650eb218e946bb06a6b52b68b6d1bfdc51e`, itself stacked on
[#2376](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2376),
[#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358),
and [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321))
and uses the frozen adjoint overlap project from
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`) together with the pinned
reconstruction framework from [#2242](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2242)
(`87a4bc7edd4cc822a08ee714a90d0248bde90756`).

From the repository root with those commits fetched, use Bash and a fresh
scratch directory. Set `MATH` to a Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_exact_clauses_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 87a4bc7edd4cc822a08ee714a90d0248bde90756 \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean |
  tar -xf - -C "$scratch/research"
git archive 5de37650eb218e946bb06a6b52b68b6d1bfdc51e \
  n1/research/target_uniform_order_20261231/TargetUniformOrder \
  n1/research/target_product_readings_20261231/TargetProductReadings \
  n1/research/target_product_periods_20261231/TargetProductPeriods \
  n1/research/target_cell_bounds_20261231/CellPort.lean \
  n1/research/target_cell_bounds_20261231/TargetCellBounds \
  n1/research/target_product_atlas_20261231/TargetProductAtlas |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact169
```

For the explicit-entry diagnostic build with full transitive `--fresh`
kernel replay, run the same command with
`--out proof169 --explicit-entries --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) (manifest
SHA256 `84b61a7698b44b2402e5a862ff50c6cfb9ce8540c7e8742851d462ef2796306e`)
and [780 upstream inputs](upstream.tsv) (100 assembled project modules
and 680 research inputs across #2242, #2321, #2358, #2376, and #2377,
with 5 unreachable `TargetProductAtlas` modules pruned: `EvenTable`,
`ProductTable`, `TableRoot`, `TableSuffices`, and `TargetNear`), checks
the exact 784-module root closure of `Check`, and compiles every module
in a fresh output directory with `lean -j1 --trust=0` (and
`-DwarningAsError=true` for all local modules and `Check`).

- **Inventory**: 4 local modules (`TargetExactClauses/Step13Schedule.lean`,
  `TargetExactClauses/SchwartzDifference.lean`,
  `TargetExactClauses/DerivativeLaw.lean`, and `Check.lean`), 20 client
  type checks, [46/46 axiom queries](declarations.tsv) (only `propext`,
  `Classical.choice`, and `Quot.sound` permitted), 784-module transitive
  source closure.
- **Stock build (`exact169`)**: passed in `7:34.65` wall clock
  (`--jobs 160`, exit 0, local replay PASS). The unmodified upstream
  `Paper.TargetTests` emitted the same 108 recoverable simplifier
  diagnostics (`Lean.Expr.appArg!` / `appFn!`) documented in #2321.
- **Stock standalone `--fresh` kernel replay (`kernel-exact169`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `20:53.14` (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `83f89cb1429402a319f3e451eea3536f6a714c1c860c5f577e63dacb0c2efaab`,
  `Check.olean` SHA256
  `989146b6fca31ecaf93446d796eaef76cbd11eb60a31a3861b97f882fa280d85`).
- **Explicit-entry build + `--fresh` kernel replay (`proof169`)**:
  rebuilt all 784 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full `--fresh` kernel replay passing in `28:51.65`
  (exit 0).
- **Object equivalence**: all 4/4 local `.olean` objects
  (`TargetExactClauses/Step13Schedule.olean`,
  `TargetExactClauses/SchwartzDifference.olean`,
  `TargetExactClauses/DerivativeLaw.olean`, and `Check.olean`) matched
  byte-for-byte between `exact169` and `proof169`.
