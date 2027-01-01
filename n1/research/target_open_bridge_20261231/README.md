# Step 16. OpenInputs reduction bridge: schedules, chessboard bounds, and continuum derivative law

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package stacks on [#2394](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2394)
(`9cb1d3b726e688fe92955fca838675dbfce6f197`) and
[#2402](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2402)
(`6ffd39f0ccff3481328b1ed1965640c30dd44422`) — themselves stacked on
[#2377](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2377),
[#2376](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2376),
[#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358),
and [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321)
— bridges directly into [#2395](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2395)
(`dd22143b236b3e0c26023c87fa0c06ad931add4e`, `TargetReconstruction.OpenInputs`,
stacked on [#2242](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2242)),
and was verified and packaged with Gemini on `pro5kvrdma6`.

## Result

This package builds a strict Lean 4.32 reduction bridge from
`TargetOpenBridge.ReducedOpenInputs` (and the parametric variant
`TargetOpenBridge.ParamReducedOpenInputs`) directly into
`TargetReconstruction.OpenInputs` from [#2395](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2395)
and `TargetReconstruction.superYangMills_of_openInputs`, without
altering the lattice law, field ordering, parity blocks, or continuum
target:

1. **Unconditional Section 1 choice schedules (`ChoiceSchedule.lean`)**:
   [ChoiceSchedule.lean](TargetOpenBridge/ChoiceSchedule.lean) packages
   the concrete Step 13(b) triadic schedule (`canonicalCutoff`,
   `step13Period`, `step13Sites`, `step13Beta`, `parityBlock`) together
   with `OpenChoiceSchedule`, `OpenChoiceSchedule.thin`,
   `centeredGridChoiceSchedule`, `step13ChoiceSchedule`,
   `defaultStep13Schedule`, and `step13_concrete_open_choices`,
   unconditionally discharging all 7 Section 1 choice clauses
   (`cutoff`, `period`, `periods`, `cells`, `sites`, `coupling`,
   `blocks`) while preserving `Path` and `CenteredRows` under cutoff
   subsequence thinning.
2. **Chessboard reduction of `OpenInputs.bounded` (`BoardBounded.lean`)**:
   [BoardBounded.lean](TargetOpenBridge/BoardBounded.lean) reduces
   `OpenInputs.bounded` (the uniform-in-period ordered-support Schwartz
   bound on `latticeCorrelation`) to chessboard `MarkedOrders` +
   `EvenComparison` via `TargetCellBounds.selected_bounds` and
   `TargetProductAtlas.joint_budget`
   (`openBounded_of_jointBudget`,
   `openBounded_of_markedOrders_evenComparison`,
   `OpenChoiceSchedule.openBounded_of_chessboard`), propagates
   `RawArray`, `RawArray.Bounded`, and `RawArray.Laws` losslessly along
   the selected cutoff subsequence (`thinRawArray`,
   `thinRawArray_bounded`, `thinRawArray_laws`, `castThinLimitData`),
   and re-exports the unconditional literal-target symmetries and
   conditional chessboard bounds from
   [target_actual_board_20261231](../target_actual_board_20261231/README.md)
   (`actualBoard_expectation_shift`,
   `actualBoard_expectation_linear_reflection`,
   `actualBoard_certified`, `actualBoard_uniform_expectation_bound`).
3. **Continuum derivative law from finite-lattice differences (`DerivativeBridge.lean`)**:
   [DerivativeBridge.lean](TargetOpenBridge/DerivativeBridge.lean)
   introduces `RawDifference` (exact site-0 backward difference on
   `RawArray` eventually in `(m, n)`, preserved under `RawDifference.thin`)
   and proves `rawArray_difference`,
   `cutoff_limit_derivative_of_rawDifference`,
   `period_limit_derivative_of_rawDifference`,
   `isDerivative_of_smeared_product_words`, and
   `limitData_derivative_of_rawDifference`, discharging
   `LimitData.laws.derivative` (`Deriv.IsDerivative (pointsOf W') μ v (d μ v)`)
   from `RawDifference X` plus algebraic quotient compatibility
   `diff_proj : ∀ μ r, π (D μ r) = d μ (π r)` via `#2395`'s
   `OneSite.Difference`, `Bounds`, and `pointsFromWords` together with
   [target_exact_clauses_20261231](../target_exact_clauses_20261231/README.md).
4. **Reduced master root routing (`ReducedRoot.lean`)**:
   [ReducedRoot.lean](TargetOpenBridge/ReducedRoot.lean) defines
   `ReducedLowerLaws`, `ReducedLimitData`, `ParamReducedOpenInputs`, and
   `ReducedOpenInputs`, constructs exact `#2395` `OpenInputs` via
   `ParamReducedOpenInputs.toOpenInputs` and
   `ReducedOpenInputs.toOpenInputs`, and routes directly through
   `TargetReconstruction.superYangMills_of_openInputs`:
   `superYangMills_of_paramReducedOpenInputs : Nonempty ParamReducedOpenInputs → Paper.SuperYangMills`
   and
   `superYangMills_of_reducedOpenInputs : Nonempty ReducedOpenInputs → Paper.SuperYangMills`.

| Entry | What the proof gives |
| --- | --- |
| [parityBlock_blocks](TargetOpenBridge/ChoiceSchedule.lean) / [parityBlock_eq_self](TargetOpenBridge/ChoiceSchedule.lean) / [canonicalCutoff_isCutoff](TargetOpenBridge/ChoiceSchedule.lean) | Unconditional parity-block projection (lossless on parity-respecting `Z`) and `IsCutoff` witness |
| [step13Period_pos](TargetOpenBridge/ChoiceSchedule.lean) / [step13Period_tendsto](TargetOpenBridge/ChoiceSchedule.lean) / [step13Period_cells](TargetOpenBridge/ChoiceSchedule.lean) / [step13Sites_tendsto](TargetOpenBridge/ChoiceSchedule.lean) / [step13Beta_tendsto](TargetOpenBridge/ChoiceSchedule.lean) / [step13_concrete_open_choices](TargetOpenBridge/ChoiceSchedule.lean) | Unconditional discharge of all 7 Section 1 `OpenInputs` choice clauses with `Path` and `CenteredRows` |
| [openBounded_of_jointBudget](TargetOpenBridge/BoardBounded.lean) / [openBounded_of_markedOrders_evenComparison](TargetOpenBridge/BoardBounded.lean) / [OpenChoiceSchedule.openBounded_of_chessboard](TargetOpenBridge/BoardBounded.lean) | Reduction of `OpenInputs.bounded` to chessboard `MarkedOrders` + `EvenComparison` along a selected cutoff subsequence |
| [thinRawArray_bounded](TargetOpenBridge/BoardBounded.lean) / [thinRawArray_laws](TargetOpenBridge/BoardBounded.lean) / [actualBoard_expectation_shift](TargetOpenBridge/BoardBounded.lean) / [actualBoard_expectation_linear_reflection](TargetOpenBridge/BoardBounded.lean) / [actualBoard_certified](TargetOpenBridge/BoardBounded.lean) / [actualBoard_uniform_expectation_bound](TargetOpenBridge/BoardBounded.lean) | Lossless subsequence transfer for `RawArray` bounds/laws and `TargetActualBoard` literal-target symmetries and chessboard certification |
| [rawArray_difference](TargetOpenBridge/DerivativeBridge.lean) / [cutoff_limit_derivative_of_rawDifference](TargetOpenBridge/DerivativeBridge.lean) / [isDerivative_of_smeared_product_words](TargetOpenBridge/DerivativeBridge.lean) / [limitData_derivative_of_rawDifference](TargetOpenBridge/DerivativeBridge.lean) | Passage from finite-lattice `RawDifference` + `diff_proj` to pointwise `LimitData.laws.derivative` (`Deriv.IsDerivative`) |
| [ParamReducedOpenInputs.toOpenInputs](TargetOpenBridge/ReducedRoot.lean) / [ReducedOpenInputs.toOpenInputs](TargetOpenBridge/ReducedRoot.lean) / [superYangMills_of_paramReducedOpenInputs](TargetOpenBridge/ReducedRoot.lean) / [superYangMills_of_reducedOpenInputs](TargetOpenBridge/ReducedRoot.lean) | Exact assembly of `#2395` `TargetReconstruction.OpenInputs` and routing to `Paper.SuperYangMills` |

See the [external client](Check.lean) for the exact 29 checked statements.

### Clause-by-clause reduction: `#2395 OpenInputs` → `ReducedOpenInputs`

| Section | `#2395 OpenInputs` clause | Status | Disposition in `ReducedOpenInputs` (and `ParamReducedOpenInputs`) |
| --- | --- | --- | --- |
| 1. Choices | `cutoff : IsCutoff c` | **DISCHARGED** | Proved unconditionally via `canonicalCutoff_isCutoff` (`centered_grid` + `Step13Schedule`). |
| 1. Choices | `period : ∀ m, 0 < p m` | **DISCHARGED** | Proved unconditionally via `step13Period_pos` (`triadicPeriod 1`; general `cellPeriod_pos` in `ParamReducedOpenInputs`). |
| 1. Choices | `periods : Tendsto p atTop atTop` | **DISCHARGED** | Proved unconditionally via `step13Period_tendsto` (`cellPeriod_tendsto`). |
| 1. Choices | `cells : ∃ ℓ > 0, ∀ᶠ m, ∃ H, p m = 2 * H * ℓ` | **DISCHARGED** | Proved unconditionally via `step13Period_cells` (`cellPeriod_cells`). |
| 1. Choices | `sites : ∀ m, Tendsto (N m · : ℝ) atTop atTop` | **DISCHARGED** | Proved unconditionally via `step13Sites_tendsto` (`tiledSize canonicalBlockSize dyadicTiles`), preserved under cutoff thinning `depths φ`. |
| 1. Choices | `coupling : ∀ m, Tendsto (β m) atTop atTop` | **DISCHARGED** | Proved unconditionally via `step13Beta_tendsto` (`step13Coupling`, preserved under `depths φ`); general `β` supported in `ParamReducedOpenInputs`. |
| 1. Choices | `blocks : ¬(l.fermionic ↔ l'.fermionic) → Z m n l l' = 0` | **DISCHARGED** | Proved unconditionally via `parityBlock_blocks` on `parityBlock Z₀` (lossless: `parityBlock Z = Z` for every parity-respecting `Z`). |
| 1. Choices | `X : RawArray p N Z` | **OPEN (data + finite identities)** | Kept in `ReducedOpenInputs.X`; thinned losslessly along the selected cutoff subsequence `φ` via `thinRawArray X φ`. |
| 2. Finite lattices | `words : X.Bounded c β` | **OPEN (Step 14 estimate)** | Kept honestly in `ReducedOpenInputs.words`; transferred via `thinRawArray_bounded`. |
| 2. Finite lattices | `bounded` (uniform-in-period ordered-support Schwartz bound on `latticeCorrelation`) | **REDUCED** | Replaced by chessboard `MarkedOrders` + `EvenComparison` (`BoardBounded`: `TargetCellBounds.selected_bounds` + `TargetProductAtlas.joint_budget` selects a uniform cutoff subsequence `φ` on which `JointBudget` gives `OpenInputs.bounded`). Torus shift (`actual_expectation_shift`), linear reflection (`actual_expectation_linear_reflection`), and vacuum positivity (`Paper.step03`) are unconditionally discharged via `TargetActualBoard`; half-space two-vector RP (`ActualTwoVectorRP`) and homogeneous fill estimates (`ActualHomogeneousBounds`) remain open analytic inputs feeding `EvenComparison`. |
| 3. Cutoff limits | `laws` (`rotation`, `reflection`, `many`) | **OPEN (Steps 5, 15, 17, 18, 20)** | Kept honestly in `ReducedOpenInputs.laws`; transferred via `thinRawArray_laws`. |
| 4. Period limits | `LimitData.laws.derivative` (`Deriv.IsDerivative (pointsOf W') μ v (d μ v)`) | **DISCHARGED / REDUCED** | Removed from `ReducedLowerLaws` and proved in `DerivativeBridge.limitData_derivative_of_rawDifference` from finite-lattice `RawDifference X` (exact site-0 backward difference eventually in `(m, n)`) + algebraic quotient compatibility `diff_proj : ∀ μ r, π (D μ r) = d μ (π r)`. |
| 4. Period limits | Remaining `LimitData` / `ReducedLowerLaws`, Ward, `approximated`, `flux`, and `interaction` clauses (`π, onto, kernel, rot, star, label, faithful, W', limit, M, finite, approximated, momentum, algebra, variation.{antisymmetric, spin, mean}, laws.{conserved, w_ne, upper, lower}, labels, flux, interaction`) | **OPEN (Steps 17, 22, 23, 26–30)** | Isolated explicitly and honestly in `ReducedLimitData` / `ReducedLowerLaws`. |

### Scope and limitations

This is a **conditional** structural reduction bridge for
[#2395](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2395)
and [Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524).
It makes **no claim** of an unconditional construction, Step 16 completion,
completion of [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
mass gap, score change, or acceptance ledger update. All remaining
analytic, lattice-estimate, symmetry, Ward, `approximated`, `flux`, and
`interaction` hypotheses listed as `OPEN` or `REDUCED` in the table
above remain genuine open inputs in `ReducedOpenInputs` and
`ParamReducedOpenInputs`.

## Reproduce

This package stacks on [#2394](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2394)
(`9cb1d3b726e688fe92955fca838675dbfce6f197`) and
[#2402](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2402)
(`6ffd39f0ccff3481328b1ed1965640c30dd44422`) — themselves stacked on
[#2377](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2377),
[#2376](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2376),
[#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358),
and [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321)
— and uses the frozen adjoint overlap project from
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`) together with the pinned
`OpenInputs` framework from [#2395](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2395)
(`dd22143b236b3e0c26023c87fa0c06ad931add4e`, stacked on
[#2242](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2242)).

Note on `upstream.tsv` commit pinning: following the same precedent as
[#2394](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2394)
and [#2402](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2402),
this branch does not merge the unmerged `#2395` tree into the PR diff.
Instead, `n1/research/target_reconstruction_20261230` (747 modules) and
`n1/research/overlap_actual_source_20261231/translation` (5 modules) are
extracted directly from `dd22143b236b3e0c26023c87fa0c06ad931add4e` (whose
pre-`#2286` comment headers in `TargetReconstruction/Statements.lean` and
`TargetReconstruction/Statements/Sectors.lean` match `upstream.tsv`
1,016/1,016 byte-for-byte).

From the repository root with those commits fetched, use Bash and a fresh
scratch directory. Set `MATH` to a Mathlib checkout at
`81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
pkg="$PWD/n1/research/target_open_bridge_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive dd22143b236b3e0c26023c87fa0c06ad931add4e \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_actual_source_20261231/translation |
  tar -xf - -C "$scratch/research"
git archive 9cb1d3b726e688fe92955fca838675dbfce6f197 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean \
  n1/research/target_uniform_order_20261231/TargetUniformOrder \
  n1/research/target_product_readings_20261231/TargetProductReadings \
  n1/research/target_product_periods_20261231/TargetProductPeriods \
  n1/research/target_cell_bounds_20261231/CellPort.lean \
  n1/research/target_cell_bounds_20261231/TargetCellBounds \
  n1/research/target_product_atlas_20261231/TargetProductAtlas \
  n1/research/target_actual_board_20261231/TargetActualBoard |
  tar -xf - -C "$scratch/research"
git archive 6ffd39f0ccff3481328b1ed1965640c30dd44422 \
  n1/research/target_exact_clauses_20261231/TargetExactClauses |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact172
```

For the explicit-entry diagnostic build with full transitive `--fresh`
kernel replay, run the same command with
`--out proof172 --explicit-entries --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) (manifest
SHA256 `2e9798586f69a150caf3b311a86c6973727e72e8afcf0f6ef29f17e3938280c0`)
and [1,116 upstream inputs](upstream.tsv) (100 assembled project modules
and 1,016 research inputs across #2242, #2321, #2358, #2376, #2377,
#2394, #2395, and #2402: 747 in `target_reconstruction_20261230`, 5 in
`overlap_actual_source_20261231/translation`, 1 in
`overlap_step16_lean_20261230`, 66 in `target_uniform_order_20261231`,
61 in `target_product_readings_20261231`, 51 in
`target_product_periods_20261231`, 49 in `target_cell_bounds_20261231`
including `CellPort.lean`, 28 in `target_product_atlas_20261231`, 5 in
`target_actual_board_20261231`, and 3 in
`target_exact_clauses_20261231`), checks the exact 1,121-module
self-contained from-source root closure of `Check`, and compiles every
module in a fresh output directory with `lean -j1 --trust=0` (and
`-DwarningAsError=true` for all 5 local modules and `Check`).

- **Inventory**: 5 local modules
  (`TargetOpenBridge/ChoiceSchedule.lean`,
  `TargetOpenBridge/BoardBounded.lean`,
  `TargetOpenBridge/DerivativeBridge.lean`,
  `TargetOpenBridge/ReducedRoot.lean`, and `Check.lean`), 29 client
  headline checks, [55/55 axiom queries](declarations.tsv) (only
  `propext`, `Classical.choice`, and `Quot.sound` permitted),
  1,121-module transitive from-source closure.
- **Stock build (`exact172`)**: passed in `8:18.65` wall clock
  (`--jobs 160` on `pro5kvrdma6`, exit 0, local replay PASS). The
  unmodified upstream `Paper.TargetTests` emitted the same 108
  recoverable simplifier diagnostics (`Lean.Expr.appArg!` / `appFn!`)
  documented in #2321 and passed `leanchecker -v Paper.TargetTests` with
  `LEAN_ABORT_ON_PANIC=1`.
- **Stock standalone `--fresh` kernel replay (`kernel-exact172`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `22:53.94` (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `1fe35c383cda08ffeb2f5f2bbb9d42442b72ec50509bc993adecb5bbcae26088`,
  `Check.olean` SHA256
  `6ebc1c24852c35c92e5df5ff62a9e4099f2622768fb7d22c36949bb6a89ae3d3`).
- **Explicit-entry build + `--fresh` kernel replay (`proof172`)**:
  rebuilt all 1,121 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full `--fresh` kernel replay passing in `29:43.28`
  (exit 0).
- **Object equivalence**: all 5/5 local `.olean` objects
  (`TargetOpenBridge/{BoardBounded,ChoiceSchedule,DerivativeBridge,ReducedRoot}.olean`
  and `Check.olean`, with `Check.olean` SHA256
  `6ebc1c24852c35c92e5df5ff62a9e4099f2622768fb7d22c36949bb6a89ae3d3`) and
  1,120/1,121 closure `.olean` objects (all except the modified
  `Paper/TargetTests.olean`) matched byte-for-byte between `exact172`
  and `proof172`.
