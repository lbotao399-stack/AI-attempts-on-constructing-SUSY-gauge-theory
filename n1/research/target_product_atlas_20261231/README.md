# Step 16. Countable product-table identification and compactly supported limit distributions

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package builds on the prior OpenAI GPT-6.3 Astra (Codex) Lean draft
(stacked on [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321),
[#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358),
and [#2376](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2376))
and was verified and packaged with Gemini on `pro5kvrdma3` (with an
implicit-argument fix at `TargetProductAtlas/Distributions.lean:28`
applied prior to full verification and kernel replay).

## Result

This package extends [target_cell_bounds_20261231](../target_cell_bounds_20261231/README.md)
and [target_product_periods_20261231](../target_product_periods_20261231/README.md)
in two directions without altering the lattice law, field ordering,
parity blocks, or continuum target:

1. **Countable product-table identification (`TableLimit`, `MarkedTable`)**:
   [Experiment.lean](TargetProductAtlas/Experiment.lean) indexes a
   countable atlas of separated region codes and dense sample tables
   (`countable_index`, `covers_factor`). Given `BoundedProducts`,
   `TableLimit` on those countable samples suffices to recover full
   `ProductLimits` (`TableLimit.box`, `TableLimit.limits`). Under
   `CenteredRows`, `Euclidean`, `TargetLabels`, and `CenteredPoints`,
   `MarkedTable` transfers to `TableLimit` along a selected cutoff
   subsequence (`MarkedTable.close`, `MarkedTable.along`), so
   `table_result` and `table_root` yield `LatticeLimit` and
   (conditionally on the remaining reconstruction inputs)
   `Paper.SuperYangMills` from `MarkedOrders`, `EvenComparison`, and
   `MarkedTable`.
2. **Pre-identification compactly supported limit distributions (`CompactDistributions`)**:
   Separating subsequence extraction from continuum target
   identification, `compact_products`, `joint_budget`, `joint_outer`,
   and `common_selection` extract a cutoff subsequence `φ` and outer
   volume subsequence `g` giving `CutoffLimits`, `JointBudget`, and
   `JointPairings` from `Path`, `CenteredRows`, `MarkedOrders`, and
   `EvenComparison` alone (without assuming a continuum candidate or
   `MarkedTable`). Linearity, continuity on each `supportModule K`, and
   compatibility across overlapping compacts (`pairing_add`,
   `pairing_smul`, `continuous_pairing`, `overlap_pairing`) assemble
   these into `CompactDistributions` (`distributions_of_joint`,
   `select_distributions`).

| Entry | What the proof gives |
| --- | --- |
| [countable_index](TargetProductAtlas/Experiment.lean) / [covers_factor](TargetProductAtlas/Experiment.lean) | Countable reading index and covering of every separated factor tuple by a coded region box |
| [ProductLimits.samples](TargetProductAtlas/ProductTable.lean) / [MarkedErrors.samples](TargetProductAtlas/ProductTable.lean) | Restriction of `ProductLimits` and `MarkedErrors` to the countable sample tables `TableLimit` and `MarkedTable` |
| [MarkedTable.close](TargetProductAtlas/EvenTable.lean) / [MarkedTable.along](TargetProductAtlas/EvenTable.lean) | Sample closeness and transfer of `MarkedTable` to `TableLimit` along `depths φ` under `BoundedProducts` |
| [TableLimit.box](TargetProductAtlas/TableSuffices.lean) / [TableLimit.limits](TargetProductAtlas/TableSuffices.lean) | Recovery of boxwise cap limits and full `ProductLimits` from `TableLimit`, `Euclidean`, and `BoundedProducts` |
| [table_result](TargetProductAtlas/TableRoot.lean) / [table_root](TargetProductAtlas/TableRoot.lean) | Conditional `LatticeLimit` and `Paper.SuperYangMills` along `depths φ` from `MarkedOrders`, `EvenComparison`, `MarkedTable`, and the remaining reconstruction hypotheses |
| [compact_products](TargetProductAtlas/CAPAverage.lean) / [joint_budget](TargetProductAtlas/JointBudget.lean) / [joint_outer](TargetProductAtlas/JointSelection.lean) | Outer subsequence `g` for `AllCaps`, uniform `JointBudget`, and `JointPairings` from `ProductEstimates` and `BoundedProducts` |
| [common_selection](TargetProductAtlas/JointSelection.lean) | Common `(φ, g)` giving `CutoffLimits`, `JointBudget`, and `JointPairings` without identifying any continuum limit |
| [pairing_add](TargetProductAtlas/LinearPairing.lean) / [pairing_smul](TargetProductAtlas/LinearPairing.lean) / [continuous_pairing](TargetProductAtlas/Regularity.lean) / [overlap_pairing](TargetProductAtlas/DistributionData.lean) | Linearity, continuity on `supportModule K`, and overlap agreement for the extracted limit pairings |
| [distributions_of_joint](TargetProductAtlas/Distributions.lean) / [select_distributions](TargetProductAtlas/Distributions.lean) | Assembly of `CompactDistributions` along `(φ, g)` from `Path`, `CenteredRows`, `MarkedOrders`, and `EvenComparison` |

See the [external client](Check.lean) for the exact 20 checked statements.

### Scope and limitations

This is a **conditional** structural reduction for parts of
[Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524).
It makes **no claim** of an unconditional construction, Step 16 completion,
mass gap, score change, or acceptance ledger update. In particular:

- `table_result`, `table_root`, and `select_distributions` separate the
  existence of compactly supported ordered limit distributions
  (`CompactDistributions`) from continuum target identification
  (`MarkedTable`), and still require `MarkedOrders`, `EvenComparison`,
  `CenteredPoints`, `Euclidean`, `TargetLabels`, `LabelLaws`,
  `UpperFluxLaws`, and `ShortDistance` (together with countable span for
  `table_root`).
- Establishing those physical lattice bounds and continuum
  identifications for the adjoint overlap trajectory remains open.
- Both the cutoff subsequence `φ` and the outer subsequence `g` are
  extracted noncomputably via diagonalization.

## Reproduce

This package stacks on [#2376](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2376)
(`cc7686c46b3b2a5f6d91e0538c96c19edb3eb49a`, itself stacked on
[#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358)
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
pkg="$PWD/n1/research/target_product_atlas_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 87a4bc7edd4cc822a08ee714a90d0248bde90756 \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean |
  tar -xf - -C "$scratch/research"
git archive cc7686c46b3b2a5f6d91e0538c96c19edb3eb49a \
  n1/research/target_uniform_order_20261231/TargetUniformOrder \
  n1/research/target_product_readings_20261231/TargetProductReadings \
  n1/research/target_product_periods_20261231/TargetProductPeriods \
  n1/research/target_cell_bounds_20261231/CellPort.lean \
  n1/research/target_cell_bounds_20261231/TargetCellBounds |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact167
```

For the explicit-entry diagnostic build with full transitive `--fresh`
kernel replay, run the same command with
`--out proof167 --explicit-entries --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) (manifest
SHA256 `0a1beb2c0ec83464adc4794496e2e87b68eb11bf9a511f40380bb31486efb07f`)
and [757 upstream inputs](upstream.tsv) (100 assembled project modules
and 657 research inputs across #2242, #2321, #2358, and #2376), checks
the exact 786-module root closure of `Check`, and compiles every module
in a fresh output directory with `lean -j1 --trust=0` (and
`-DwarningAsError=true` for all local modules and `Check`).

- **Inventory**: 29 local modules (28 modules under
  `TargetProductAtlas/` and `Check.lean`), 20 client type checks,
  [75 axiom queries](declarations.tsv) (only `propext`,
  `Classical.choice`, and `Quot.sound` permitted), 786-module transitive
  source closure.
- **Stock build (`exact167`)**: passed in `9:20.02` wall clock
  (`--jobs 160` on `pro5kvrdma3`, exit 0, local replay PASS). The
  unmodified upstream `Paper.TargetTests` emitted the same 108
  recoverable simplifier diagnostics (`Lean.Expr.appArg!` / `appFn!`)
  documented in #2321 and passed `leanchecker -v Paper.TargetTests` with
  `LEAN_ABORT_ON_PANIC=1`.
- **Stock standalone `--fresh` kernel replay (`kernel-exact167`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `22:03.51` (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `9d91934324ca6f519b39873df4dd560e73b801ac8a0ac065b56a6e669f793ec5`,
  `Check.olean` SHA256
  `956fcbe28e04292fad242040944d3810c2351f0061a6cc5fbb3f156e0bc4ae4b`).
- **Explicit-entry build + `--fresh` kernel replay (`proof167`)**:
  rebuilt all 786 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full `--fresh` kernel replay passing in `28:57.84`
  (exit 0).
- **Object equivalence**: all 29/29 local `.olean` objects
  (`TargetProductAtlas/*.olean` and `Check.olean`) matched byte-for-byte
  between `exact167` and `proof167`.
