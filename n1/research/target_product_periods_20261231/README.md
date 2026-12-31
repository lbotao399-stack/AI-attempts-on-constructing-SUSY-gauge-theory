# Step 16. Shared cutoff depths and compensated marked limits across periods

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package builds on the prior OpenAI GPT-6.3 Astra (Codex) draft
(`target_uniform_order_20261231` and `target_product_readings_20261231` in
[#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321))
and was packaged and verified with Gemini.

## Result

This package extends the single-sequence ordered-product reduction of
[target_product_readings_20261231](../target_product_readings_20261231/README.md)
to the two-index period/cutoff arrays of `LatticeLimit` without altering
the lattice law, field ordering, parity blocks, or continuum target.

For a fixed Euclidean candidate `E : Euclidean o G`, `period_iff`
characterizes `LatticeLimit` on the original two-index arrays by `Path`,
`ProductEstimates`, and `ProductLimits`. Using `ProductEstimates` alone,
`ProductEstimates.compact` extracts a single shared cutoff subsequence
`φ : ℕ → ℕ` (uniform across periods, arities, field words, and ordered
compacts) along which every compactly supported joint ordered test has a
cutoff limit (`CutoffLimits`), and `shared_limit` combines this with
`ProductClose` to obtain `LatticeLimit` on the refined arrays
`depths φ N`, `depths φ a`, `depths φ β`, `depths φ Z`.

Under an admissible path `P` and row centering `CenteredRows N c`,
`raw_order_iff`, `raw_error_iff`, `marked_orders_iff`, and
`marked_error_iff` reduce `ProductEstimates` and `ProductClose` to
`CenteredPoints` together with `MarkedOrders` and `MarkedErrors` on
covered even-parity marked integrals. Given a compensated vacuum limit
`VacuumLimit P w Δ`, `weighted_marked_iff` transfers these to
`WeightedOrders` and `WeightedErrors`; `joint_compact` extracts a common
cutoff subsequence with both `CutoffLimits` and `CompensatedLimits` prior
to identifying any continuum candidate; and `compensated_limit` /
`compensated_root` reconstruct `LatticeLimit` and (conditionally on the
remaining reconstruction inputs) `Paper.SuperYangMills`.

| Entry | What the proof gives |
| --- | --- |
| [common_rows](TargetProductPeriods/CommonRows.lean) | Uniform outer threshold and inner-limit bound on a product neighbourhood from pointwise product reads and `ProductOrder` |
| [period_iff](TargetProductPeriods/PeriodProducts.lean) | Characterization of the original two-index `LatticeLimit` by `Path`, `ProductEstimates`, and `ProductLimits` |
| [ProductEstimates.compact](TargetProductPeriods/OneDepth.lean) | One shared cutoff subsequence `φ` giving `CutoffLimits` across all periods, arities, labels, and ordered compacts |
| [shared_limit](TargetProductPeriods/OneDepth.lean) | `LatticeLimit` along the shared cutoff refinement `depths φ` from `Path`, `ProductEstimates`, and `ProductClose` |
| [raw_order_iff](TargetProductPeriods/RawEquivalence.lean) / [raw_error_iff](TargetProductPeriods/RawEquivalence.lean) | Equivalence of covered marked-integral bounds/errors with `ProductOrder` and `Close` on separated boxes |
| [marked_error_iff](TargetProductPeriods/MarkedLimit.lean) / [marked_necessary](TargetProductPeriods/MarkedLimit.lean) | Equivalence and necessity of `CenteredPoints`, `MarkedOrders`, and `MarkedErrors` under `CenteredRows` |
| [weighted_marked_iff](TargetProductPeriods/WeightLimit.lean) | Equivalence between compensated `(WeightedOrders, WeightedErrors)` and `(MarkedOrders, MarkedErrors)` under `VacuumLimit` |
| [joint_compact](TargetProductPeriods/JointCompact.lean) | Common cutoff subsequence yielding `CutoffLimits` and `CompensatedLimits` before identifying any continuum limit |
| [compensated_limit](TargetProductPeriods/WeightLimit.lean) / [compensated_root](TargetProductPeriods/WeightLimit.lean) | Conditional `LatticeLimit` and `Paper.SuperYangMills` along `depths φ` from compensated vacuum/marked inputs and the remaining reconstruction hypotheses |
| [centered_grid](TargetProductPeriods/CenterGrid.lean) | Kinematic example: one cutoff `c` working across all mesh refinements and prescribed periods `d m` on tiled sizes |

See the [external client](Check.lean) for the exact 19 checked statements.

### Scope and limitations

This is a **conditional** structural reduction for parts of
[Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524).
It makes **no claim** of an unconditional construction, Step 16 completion,
mass gap, score change, or acceptance ledger update. In particular:

- `centered_grid` constructs only a kinematic regulator grid satisfying
  the size, period, and centering hypotheses (`Path`, `CenteredRows`,
  `N * a = d m`); it does not establish `VacuumLimit`, `WeightedOrders`,
  `WeightedErrors`, `MarkedOrders`, or `MarkedErrors` for the physical
  trajectory.
- `compensated_root` remains conditional on all remaining reconstruction
  inputs: the Euclidean candidate `Euclidean o G`, `TargetLabels`,
  `CenteredPoints`, `LabelLaws`, `UpperFluxLaws`, `ShortDistance`, and
  countable span.
- The shared cutoff subsequence `φ` is extracted noncomputably via Baire
  and diagonalization over a countable atlas of ordered compacts.

## Reproduce

This package stacks on [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321)
(`db511586afc5e0567f1b2ac5abe2e2b81fc98a4e`) and uses the frozen adjoint
overlap project from [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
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
pkg="$PWD/n1/research/target_product_periods_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 87a4bc7edd4cc822a08ee714a90d0248bde90756 \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean |
  tar -xf - -C "$scratch/research"
git archive db511586afc5e0567f1b2ac5abe2e2b81fc98a4e \
  n1/research/target_uniform_order_20261231/TargetUniformOrder \
  n1/research/target_product_readings_20261231/TargetProductReadings |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 118 --out exact165
```

For the explicit-entry diagnostic build with full transitive `--fresh`
kernel replay, run the same command with
`--out proof165 --explicit-entries --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) (manifest
SHA256 `f07753e2337bdac5fe6d9274b4f5192f74096c0ab2184899028b62e0d556d74e`)
and [657 upstream inputs](upstream.tsv) (100 assembled project modules
and 557 research inputs across #2242 and #2321), checks the exact
709-module root closure of `Check`, and compiles every module in a fresh
output directory with `lean -j1 --trust=0` (and `-DwarningAsError=true`
for all local modules and `Check`).

- **Inventory**: 51 local modules under `TargetProductPeriods/`,
  `Check.lean` (19 client examples), [124 axiom queries](declarations.tsv)
  (only `propext`, `Classical.choice`, and `Quot.sound` permitted),
  709-module transitive source closure.
- **Stock build (`exact165`)**: passed in `7:59.17` wall clock
  (`--jobs 118`, exit 0, local replay PASS). The unmodified upstream
  `Paper.TargetTests` emitted the same 108 recoverable simplifier
  diagnostics (`Lean.Expr.appArg!` / `appFn!`) documented in #2321 and
  passed `leanchecker -v Paper.TargetTests` with `LEAN_ABORT_ON_PANIC=1`.
- **Stock standalone `--fresh` kernel replay (`kernel-exact165`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `23:49.12` (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `7234cc6e65b222d7ce2e81e9cc550975a77ed6c28dd03b9f2160ad563ec2d143`,
  `Check.olean` SHA256
  `906bd4825f9aa3928cd4635d96d2b7bc8d4edd48dc4206a2ba03cea83d820ad3`).
- **Explicit-entry build + `--fresh` kernel replay (`proof165`)**:
  rebuilt all 709 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full `--fresh` kernel replay passing in `29:14.85`
  (exit 0).
- **Object equivalence**: all 52 local `.olean` objects
  (`TargetProductPeriods/*.olean` and `Check.olean`) matched
  byte-for-byte between `exact165` and `proof165`.
