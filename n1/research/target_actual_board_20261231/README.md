# Step 16. Exact torus shift/reflection covariance, actual-board carrier, and centered-grid atlas bridge

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package stacks on [#2321](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2321),
[#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358),
[#2376](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2376),
and [#2377](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2377),
and was verified and packaged with Gemini on `pro5kvrdma5`/`pro5kvrdma6`.

## Result

This package connects the literal `Paper.Target` lattice expectation
(`Paper.latticeIntegral`, `Paper.expectation`, `Paper.step03`) and
`TargetProductPeriods.centered_grid` directly to
[target_cell_bounds_20261231](../target_cell_bounds_20261231/README.md)
and [target_product_atlas_20261231](../target_product_atlas_20261231/README.md)
without altering the lattice law, field ordering, parity blocks, or
continuum target:

1. **Exact `ℤ⁴` torus shift covariance (`TorusShift.lean`)**:
   [TorusShift.lean](TargetActualBoard/TorusShift.lean) proves exact
   `ℤ⁴` (`Index`) torus shift covariance directly on the literal
   `Paper.Target` functional (`wilsonWeight_translate`,
   `actual_latticeIntegral_shift`, `actual_expectation_shift`),
   accounting for the doubled fine gauge lattice (`GaugeField (N * 2)`),
   Wilson weight and cutoff, antiperiodic overlap seam
   (`Paper.opposite N`), and determinant-one Grassmann change of
   variables.
2. **Exact AP-cut-preserving linear reflection and cell-wall alignment
   (`TorusReflection.lean`)**:
   [TorusReflection.lean](TargetActualBoard/TorusReflection.lean) proves
   exact invariance of `Paper.latticeIntegral` and `Paper.expectation`
   under the cut-preserving linear reflection `reflectObs μ` along every
   axis `μ : Fin 4` (`actual_latticeIntegral_linear_reflection`,
   `actual_expectation_linear_reflection`), via SU(2) Haar inversion
   invariance (`actual_haar_invInvariant`), Wilson weight and cutoff
   invariance, overlap covariance, and a determinant-one Berezin change
   of variables. On any tiled even torus `N.val = 2 * H * m`,
   `reflectSite_shiftedCellOf` proves exact intertwining of
   `reflectSite (opposite N) μ` with `TargetReconstruction.Cells.reflect μ`
   on `Cell H`, placing the AP seam directly on the half-torus reflection
   wall.
3. **Actual-board carrier on `Paper.expectation` (`ActualBoardLaw.lean`)**:
   [ActualBoardLaw.lean](TargetActualBoard/ActualBoardLaw.lean) discharges
   strict vacuum denominator positivity and nonvanishing directly from
   `Paper.step03` (`actual_vacuum_ne`, `actual_vacuum_ratio_pos`), proves
   unconditional shift and linear-reflection norm invariance for any
   covariant `ActualBoard` (`ActualBoard.expectation_shift_norm`,
   `ActualBoard.expectation_reflect_norm`), and isolates the remaining
   analytic inputs (`ActualTwoVectorRP` and `ActualHomogeneousBounds`) to
   derive chessboard bounds and `Certified` word bounds
   (`ActualBoard.positive_weight_bound`,
   `ActualBoard.uniform_expectation_bound`, `ActualBoard.certified`),
   along with the split-integral algebraic reduction
   `two_vector_rp_of_split_integral`.
4. **Centered-grid geometry compatibility (`CenteredGridGeometry.lean`)**:
   [CenteredGridGeometry.lean](TargetActualBoard/CenteredGridGeometry.lean)
   instantiates `TargetCellBounds.Grid`, `CanPlace`, and `Placeable`
   directly on `TargetProductPeriods.centered_grid` with the literal
   lattice spacing `fixedSpacing d (tiledSize B M)`, both for unit-cell
   rows (`centeredGrid_unitCellGrid`, `centeredGrid_eventually_placeable`)
   and multi-cell rows (`centeredGrid_multiCellGrid`,
   `centeredGrid_multiCell_eventually_placeable`).
5. **End-to-end atlas bridge (`AtlasBridge.lean`)**:
   [AtlasBridge.lean](TargetActualBoard/AtlasBridge.lean) lifts
   `ActualBoard` realizations into `GridFills` and `CanonicalRow`
   (`gridFills_of_actualBoard`, `canonicalRow_on_centered_grid`,
   `canonicalRow_on_multiCell_centered_grid`) and wires `centered_grid`
   directly into `TargetCellBounds` and `TargetProductAtlas`
   (`centered_grid_selected_bounds`,
   `centered_grid_select_distributions`, `centered_grid_table_root`).

| Entry | What the proof gives |
| --- | --- |
| [wilsonWeight_translate](TargetActualBoard/TorusShift.lean) / [actual_latticeIntegral_shift](TargetActualBoard/TorusShift.lean) / [actual_expectation_shift](TargetActualBoard/TorusShift.lean) | Exact `ℤ⁴` torus shift invariance of `Paper.wilsonWeight`, `Paper.latticeIntegral`, and `Paper.expectation` |
| [reflectSite_shiftedCellOf](TargetActualBoard/TorusReflection.lean) / [reflectObs_involutive](TargetActualBoard/TorusReflection.lean) / [actual_expectation_linear_reflection](TargetActualBoard/TorusReflection.lean) | Cell-wall intertwining of `reflectSite (opposite N) μ` with `Cells.reflect μ` on `N = 2 H m`, involution of `reflectObs`, and exact AP-cut-preserving linear reflection invariance of `Paper.expectation` |
| [actual_vacuum_ne](TargetActualBoard/ActualBoardLaw.lean) / [actual_vacuum_ratio_pos](TargetActualBoard/ActualBoardLaw.lean) | Unconditional vacuum denominator nonvanishing and positivity directly from `Paper.step03` |
| [ActualBoard.expectation_shift_norm](TargetActualBoard/ActualBoardLaw.lean) / [ActualBoard.expectation_reflect_norm](TargetActualBoard/ActualBoardLaw.lean) | Unconditional shift and linear-reflection norm invariance for covariant tilings on `Paper.expectation` |
| [ActualBoard.positive_weight_bound](TargetActualBoard/ActualBoardLaw.lean) / [ActualBoard.uniform_expectation_bound](TargetActualBoard/ActualBoardLaw.lean) / [ActualBoard.certified](TargetActualBoard/ActualBoardLaw.lean) | Chessboard price bound, uniform expectation bound, and `Certified` word bound conditional on `ActualTwoVectorRP` and `ActualHomogeneousBounds` |
| [centeredGrid_unitCellGrid](TargetActualBoard/CenteredGridGeometry.lean) / [centeredGrid_multiCellGrid](TargetActualBoard/CenteredGridGeometry.lean) / [centeredGrid_eventually_placeable](TargetActualBoard/CenteredGridGeometry.lean) | Exact `Grid`, `CanPlace`, and `Placeable` compatibility on `TargetProductPeriods.centered_grid` |
| [gridFills_of_actualBoard](TargetActualBoard/AtlasBridge.lean) / [canonicalRow_on_centered_grid](TargetActualBoard/AtlasBridge.lean) / [canonicalRow_on_multiCell_centered_grid](TargetActualBoard/AtlasBridge.lean) | Lifting `ActualBoard` realizations to `GridFills` and `CanonicalRow` on `centered_grid` |
| [centered_grid_selected_bounds](TargetActualBoard/AtlasBridge.lean) / [centered_grid_select_distributions](TargetActualBoard/AtlasBridge.lean) / [centered_grid_table_root](TargetActualBoard/AtlasBridge.lean) | End-to-end wiring of `centered_grid` into `CutoffLimits`/`BoundedProducts`, `CompactDistributions`, and conditional `Paper.SuperYangMills` |

See the [external client](Check.lean) for the exact 20 checked statements.

### Scope and limitations (proved vs. open)

This is a **conditional** structural bridge for parts of
[Step 16](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42f7a7c53f36b457914ee117de7a1a465633b998/paper/details.tex#L514-L524).
It makes **no claim** of an unconditional construction, Step 16 completion,
mass gap, score change, or acceptance ledger update.

- **Proved unconditionally on literal `Paper.Target`**:
  - Exact `ℤ⁴` shift invariance (`actual_expectation_shift`,
    `ActualBoard.expectation_shift_norm`).
  - Exact AP-cut-preserving linear reflection invariance
    (`actual_expectation_linear_reflection`,
    `ActualBoard.expectation_reflect_norm`).
  - Exact cell-wall intertwining (`reflectSite_shiftedCellOf`) on every
    tiled even torus `N.val = 2 * H * m`.
  - Strict vacuum denominator positivity (`Paper.step03` via
    `actual_vacuum_ne` and `actual_vacuum_ratio_pos`).
  - Exact `centered_grid` ↔ `Grid` / `CanPlace` / `CanonicalRow`
    compatibility (`centeredGrid_unitCellGrid`,
    `centeredGrid_multiCellGrid`, `centeredGrid_eventually_placeable`,
    `canonicalRow_on_centered_grid`,
    `canonicalRow_on_multiCell_centered_grid`).
- **Structural observation on raw reflection positivity**:
  - Raw `Paper.expectation` does **not** naively satisfy local
    half-space reflection positivity across a reflection hyperplane: the
    overlap Dirac operator uses the nonlocal matrix sign function
    `cfc Real.sign (hermitianWilson)` and the compactly supported
    plaquette cutoff `IsCutoff c` (`‖U_p - 1‖ ≤ 1/1000`) has negative
    Peter-Weyl coefficients. Accordingly, the auxiliary
    reflection-positive comparison law in `TargetCellBounds`
    (`compare_fills` / `EvenComparison`) is essential rather than
    redundant.
- **Remaining open analytic hypotheses (explicitly isolated, none faked)**:
  - `ActualTwoVectorRP` (or a reflection-positive comparison family
    supplying `EvenComparison` / `compare_fills`),
  - `ActualHomogeneousBounds` (`PureVacuum` lower bound and occupied
    `FillBound` upper bound),
  - `MarkedOrders` and `MarkedTable`,
  - Continuum reconstruction data (`CenteredPoints`, `Euclidean`,
    `TargetLabels`, `LabelLaws`, `UpperFluxLaws`, `ShortDistance`, plus
    countable span for `centered_grid_table_root`).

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
pkg="$PWD/n1/research/target_actual_board_20261231"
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
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact168
```

For the explicit-entry diagnostic build with full transitive `--fresh`
kernel replay, run the same command with
`--out proof168 --explicit-entries --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS) (manifest
SHA256 `c7c2f80752ec1e9b134d18d3745a5c57ee78b1d728886ebf55743b55814a3131`)
and [785 upstream inputs](upstream.tsv) (100 assembled project modules
and 685 research inputs across #2242, #2321, #2358, #2376, and #2377),
checks the exact 791-module root closure of `Check`, and compiles every
module in a fresh output directory with `lean -j1 --trust=0` (and
`-DwarningAsError=true` for all local modules and `Check`).

- **Inventory**: 6 local modules (`TorusShift`, `TorusReflection`,
  `ActualBoardLaw`, `CenteredGridGeometry`, `AtlasBridge` under
  `TargetActualBoard/`, and `Check.lean`), 20 client type checks,
  [117/117 axiom queries](declarations.tsv) (only `propext`,
  `Classical.choice`, and `Quot.sound` permitted), 791-module transitive
  source closure.
- **Stock build (`exact168`)**: passed in `7:45.26` wall clock
  (`--jobs 160` on `pro5kvrdma5`/`pro5kvrdma6`, exit 0, local replay
  PASS). The unmodified upstream `Paper.TargetTests` emitted the same
  108 recoverable simplifier diagnostics (`Lean.Expr.appArg!` / `appFn!`)
  documented in #2321 and passed `leanchecker -v Paper.TargetTests` with
  `LEAN_ABORT_ON_PANIC=1`.
- **Stock standalone `--fresh` kernel replay (`kernel-exact168`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `22:12.72` (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `8c873167b907cfe681d966e0782fed8c8f43a58f7aa91f1a13b776cffa40221c`,
  `Check.olean` SHA256
  `b3d656feb78ef3b43423ca04c141fef541d6f3749357d87c1ed9f74362bb8668`).
- **Explicit-entry build + `--fresh` kernel replay (`proof168`)**:
  rebuilt all 791 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full `--fresh` kernel replay passing in `29:23.47`
  (exit 0).
- **Object equivalence**: all 6/6 local `.olean` objects
  (`TargetActualBoard/*.olean` and `Check.olean`, with `Check.olean`
  SHA256 `b3d656feb78ef3b43423ca04c141fef541d6f3749357d87c1ed9f74362bb8668`)
  matched byte-for-byte between `exact168` and `proof168`.
