# Step 16. Chessboard cell bounds, mesh placement, and selected cutoff bounds

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package builds on the prior OpenAI GPT-6.3 Astra (Codex) Lean draft
(stacked on [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321)
and [#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358))
and was verified and packaged with Gemini on `pro5kvrdma6`.

## Result

This package formalizes reflection-positivity chessboard bounds on 4D
tilings, homogeneous fill/vacuum transfer inequalities, cube-wrapped jet
estimates, uniform mesh placement avoiding bad walls, cap continuity, and
shared cutoff selection yielding `BoundedProducts` on top of
[target_product_periods_20261231](../target_product_periods_20261231/README.md),
without altering the lattice law, field ordering, parity blocks, or
continuum target.

At the tiling layer, [CellPort.lean](CellPort.lean) establishes
`tiling_le_one`, and `TargetCellBounds` lifts this under `Reflects` and
`PureEstimate` to weighted and finite chessboard inequalities
(`positive_weight`, `weighted_chessboard`, `finite_chessboard`). Under
homogeneous fill and vacuum assumptions (`PureVacuum.filled_estimate`,
`Fills`, `PositivePairs`), `filled_word`, `uniform_word`, and
`compare_fills` bound multi-site observables and their limits by
products of single-site weights.

At the continuum-test layer, `wrap_weighted` and `uniform_cube` transfer
cube-wrapped gauge bounds to jet seminorms, while `bad_bound`,
`place_uniform`, `placement_threshold`, and `can_place` place separated
compact boxes into shifted lattice cells away from bad walls. Combining
these with `GridFills`, `grid_limit` and `CanonicalRow.control` produce
uniform jet bounds on cutoff limits (`order_from_jets`, `order_to_jets`),
`cap_expansion` and `cap_change` control finite-difference continuity of
`capReading`, and `EvenComparison.bounded` together with
`selected_bounds` extract a shared cutoff subsequence `φ : ℕ → ℕ` giving
both `CutoffLimits` and `BoundedProducts` along `depths φ` from
`Path`, `CenteredRows`, `MarkedOrders`, and `EvenComparison`.

| Entry | What the proof gives |
| --- | --- |
| [tiling_le_one](CellPort.lean) | Core 4D reflection-positivity tiling inequality `F a ≤ 1` from homogeneous-tiling bounds |
| [positive_weight](TargetCellBounds/BoardPositive.lean) / [weighted_chessboard](TargetCellBounds/Chessboard.lean) / [finite_chessboard](TargetCellBounds/Chessboard.lean) | Weighted and finite chessboard inequalities `F a ≤ price H w a` under `Reflects` and `PureEstimate` |
| [filled_estimate](TargetCellBounds/PureVacuum.lean) / [filled_word](TargetCellBounds/FillBound.lean) / [uniform_word](TargetCellBounds/FillBound.lean) | `PureEstimate` from homogeneous vacuum/fill bounds and multi-cell word bounds under `Fills` and `PositivePairs` |
| [compare_fills](TargetCellBounds/BoardTransfer.lean) | Transfer of uniform fill bounds to limits of asymptotically equivalent sequences |
| [wrap_weighted](TargetCellBounds/Wrap.lean) / [uniform_cube](TargetCellBounds/ShiftCost.lean) | Cube-wrapped gauge-to-jet bounds uniform in box centers and regulator length |
| [bad_bound](TargetCellBounds/BadWalls.lean) / [place_uniform](TargetCellBounds/Place.lean) / [placement_threshold](TargetCellBounds/CommonShift.lean) | Bad-wall counting bound and uniform cell placement for separated bricks and compact boxes |
| [order_from_jets](TargetCellBounds/OrderFromJets.lean) / [order_to_jets](TargetCellBounds/OrderFromJets.lean) | Equivalence between uniform jet bounds and `ProductOrder` on separated boxes |
| [GridFills.bound](TargetCellBounds/GridData.lean) / [grid_limit](TargetCellBounds/CompareGrid.lean) | Uniform jet bounds from mesh `GridFills` and asymptotic limit transfer |
| [can_place](TargetCellBounds/CommonBoard.lean) / [CanonicalRow.control](TargetCellBounds/CommonBoard.lean) | Placement threshold and canonical-row control on cutoff limits of `physicalWord` |
| [cap_expansion](TargetCellBounds/CapContinuity.lean) / [cap_change](TargetCellBounds/CapContinuity.lean) | Alternating face expansion and continuity bound for `capReading` |
| [Compared.bounded](TargetCellBounds/VolumeRows.lean) / [EvenComparison.bounded](TargetCellBounds/VolumeRows.lean) | `BoundedRows` and `BoundedProducts` from `EvenComparison`, `CenteredRows`, and `CutoffLimits` |
| [selected_bounds](TargetCellBounds/SelectRows.lean) | Shared cutoff subsequence `φ` yielding both `CutoffLimits` and `BoundedProducts` along `depths φ` |

See the [external client](Check.lean) for the exact 26 checked statements.

### Scope and limitations

This is a **conditional** structural reduction for parts of
[Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524).
It makes **no claim** of an unconditional construction, Step 16 completion,
mass gap, score change, or acceptance ledger update. In particular:

- All chessboard, tiling, cell-placement, and `selected_bounds`
  inequalities are conditional on reflection positivity (`Reflects`),
  homogeneous fill and vacuum bounds (`FillBound`, `PureVacuum`, `Fills`,
  `PositivePairs`, `GridFills`), `EvenComparison`, and `MarkedOrders`.
- Establishing those physical lattice bounds for the adjoint overlap
  trajectory, identifying the continuum Euclidean candidate, and proving
  the remaining reconstruction inputs (`TargetLabels`, `CenteredPoints`,
  `LabelLaws`, `UpperFluxLaws`, `ShortDistance`, countable span) remain
  open.
- The shared cutoff subsequence `φ` in `selected_bounds` is extracted
  noncomputably via `ProductEstimates.compact`.

## Reproduce

This package stacks on [#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358)
(`3c0d0b146120291c80fbf9c4076f88a5a3b12742`, itself stacked on
[#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321)
at `db511586afc5e0567f1b2ac5abe2e2b81fc98a4e`) and uses the frozen adjoint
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
pkg="$PWD/n1/research/target_cell_bounds_20261231"
scratch="$(mktemp -d)"
mkdir "$scratch/research"
git archive 87a4bc7edd4cc822a08ee714a90d0248bde90756 \
  n1/research/target_reconstruction_20261230 \
  n1/research/overlap_step16_lean_20261230/interface/DiagonalSequence.lean |
  tar -xf - -C "$scratch/research"
git archive 3c0d0b146120291c80fbf9c4076f88a5a3b12742 \
  n1/research/target_uniform_order_20261231/TargetUniformOrder \
  n1/research/target_product_readings_20261231/TargetProductReadings \
  n1/research/target_product_periods_20261231/TargetProductPeriods |
  tar -xf - -C "$scratch/research"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research
python3 -IB -W error "$pkg/verify.py" --project project --research research \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact166
```

For the explicit-entry diagnostic build with full transitive `--fresh`
kernel replay, run the same command with
`--out proof166 --explicit-entries --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) (manifest
SHA256 `61cfd8a21668e5817910274c543962e42542660a57c0e4749f30b588b7a7649e`)
and [708 upstream inputs](upstream.tsv) (100 assembled project modules
and 608 research inputs across #2242, #2321, and #2358), checks the
exact 758-module root closure of `Check`, and compiles every module in a
fresh output directory with `lean -j1 --trust=0` (and
`-DwarningAsError=true` for all local modules and `Check`).

- **Inventory**: 50 local modules (`CellPort.lean`, 48 modules under
  `TargetCellBounds/`, and `Check.lean`), 26 client type checks,
  [139 axiom queries](declarations.tsv) (only `propext`,
  `Classical.choice`, and `Quot.sound` permitted), 758-module transitive
  source closure.
- **Stock build (`exact166`)**: passed in `8:08.93` wall clock
  (`--jobs 160` on `pro5kvrdma6`, exit 0, local replay PASS). The
  unmodified upstream `Paper.TargetTests` emitted the same 108
  recoverable simplifier diagnostics (`Lean.Expr.appArg!` / `appFn!`)
  documented in #2321 and passed `leanchecker -v Paper.TargetTests` with
  `LEAN_ABORT_ON_PANIC=1`.
- **Stock standalone `--fresh` kernel replay (`kernel-exact166`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `21:33.65` (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `7335b5c2d058b5ceabe6206f82b4cd1083878541919ca4a9d9911882141321de`,
  `Check.olean` SHA256
  `594e5d407e6eb3731f168fe873196b4e285233ef8a8a3e2165c291b83d96bac4`).
- **Explicit-entry build + `--fresh` kernel replay (`proof166`)**:
  rebuilt all 758 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full `--fresh` kernel replay passing in `28:58.20`
  (exit 0).
- **Object equivalence**: all 50/50 local `.olean` objects
  (`CellPort.olean`, `TargetCellBounds/*.olean`, and `Check.olean`)
  matched byte-for-byte between `exact166` and `proof166`.
