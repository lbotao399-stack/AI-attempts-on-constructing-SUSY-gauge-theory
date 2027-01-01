# Wave 183 Summary — `TargetSourceMoments`

Bridges Hope7Happiness's proved Step 14 **`TargetReconstruction.Recursion.SourceRecursion`** (`#2496`) to **Rows 8–9** (`ProductBounds` / `MarkedOrders` and `TargetBareTransport.bareBound`) of `BareListInputs` (`#2872`) via exact, closed `Finpartition` cumulant-to-moment theorems and explicit, non-circular reduction structures.

## 1. Environment & Upstream Pin
- **Node:** `pro5kvrdma4` (`VM-16-7-ubuntu`, 384 vCPU, load `158.27` pre-run / `149.50` post-run, `892 GiB` available RAM pre-run / `898 GiB` post-run, `3.0T` free on `/data`).
- **Command flags:** `CUDA_VISIBLE_DEVICES=""`, `nice -n 10`, `--jobs 100` (build), `LEAN_NUM_THREADS=1`, `LEAN_ABORT_ON_PANIC=1`, `--trust=0`, `-DwarningAsError=true` on all 3 local modules (`CumulantMoments.lean`, `BareBoundFromRecursion.lean`, `Check183.lean`).
- **Lean toolchain:** `Lean 4.32.0` (`8c9756b28d64dab099da31a4c09229a9e6a2ef35`).
- **`origin/main` SHA:** `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` (read-only from `worktrees/pr179`, verified clean).
- **Build & closure composition:**
  - 22 upstream modules staged directly from `origin/main` (`4` from `TargetReconstruction.Recursion` + `5` from `TargetReconstruction.Statements.{EnergyFloor, EnergyReal, EnergyFamily, ComparedWords, OneInputs}` + `2` from `TargetLabelMotion.{Smearing, Slot}` + `11` from `TargetBareTransport.*` through `FiniteBound`).
  - 1,191 read-only `.olean` symlinks from `exact178/` (untouched) placed in `$sx/work183_srcmom/build/`.
  - All `770/791` modules in the union of the `FiniteBound` / `ProductInputs` / `ProductsFromMarked` closures matched `exact178` SHA256 bit-for-bit; the only `3` differing files (`TargetReconstruction.Remaining`, `TargetReconstruction.Statements.Auxiliary`, `TargetReconstruction.Statements.Remaining`) were verified by `diff -u` to be **comment-only** changes.
  - **`Paper.TargetTests`:** present and unmodified in closure (`PAPER_TARGETTESTS_IN_CLOSURE=True`):
    - `.lean` SHA256: `d689d1cc61489a05737be90880169860b60d92898ed5670b51a2a04a3ac0910a`
    - `.olean` SHA256: `a5c81bbe9394614fe3eaca5c0203037efce2164a9fef85f2a8fcb02cb64a6307`
  - **Transitive non-Mathlib module closure of `Check183`:** `1180` modules (`51` Mathlib boundary imports).
  - **Compiled modules in `$sx/work183_srcmom/build/`:** `25/25` (`22` staged upstream + `3` local), `0` errors, `0` warnings on local modules (`TargetSourceMoments.CumulantMoments.log` and `TargetSourceMoments.BareBoundFromRecursion.log` are both 0 bytes).

## 2. Files & SHA256
| File | SHA256 | Forbidden tokens (code) |
|---|---|---|
| `TargetSourceMoments/CumulantMoments.lean` | `7919c194fb620decbf324e98648dc48e61d6906c381ed11f8c9634e3cf700e89` | `0` |
| `TargetSourceMoments/BareBoundFromRecursion.lean` | `452eacbe8effb7b5fcd594efda4e03c128cb9cd055e477b5f97a8de7bfa0e808` | `0` |
| `Check183.lean` | `0fdb33ef70c3dde32cca3c7e692b15918978296541126aa1f6195811842097c0` | `0` |

## 3. What Is Proved (Closed, Non-Circular)

### `TargetSourceMoments.CumulantMoments`
1. **Combinatorics over `Finpartition`:**
   - `bell`, `one_le_bell`, `card_finpartition_eq_bell : Fintype.card (Finpartition I) = bell I.card`
   - `finpartition_card_parts_le : #π.parts ≤ I.card`, `finpartition_parts_nonempty_of_nonempty`
   - `finpartition_prod_prod_eq`, `finpartition_sum_sum_eq`, `finpartition_sum_e_eq : ∑ J ∈ π.parts, A.e J = A.e I`
2. **Full moment sums & normed-space triangle bounds:**
   - `fullMoment`, `normFullMoment`, `weightedFullMoment`, `fullMoment_nonneg`, `normFullMoment_nonneg`
   - `weightedFullMoment_eq : weightedFullMoment G w I = normFullMoment G I * ∏ i ∈ I, w i`
   - `norm_cumulantSum_le`, `norm_cumulantSum_le_one`, `norm_weighted_cumulantSum_le`
3. **General partition-product bounds (both scale conventions):**
   - `prod_le_of_one_le_M`, `fullMoment_le_of_one_le_M` (matching `SourceRecursion`, `1 ≤ A.M s`, subadditive/additive `e`)
   - `fullMoment_le_of_M_le_one` (dual convention `0 < M ≤ 1`, superadditive `e`)
   - `schedule_one_le_M`, `schedule_pos_M`, `schedule_M_zero`
   - `fullMoment_le_of_schedule_bound`, `nonlinear_bound_of_schedule_bound` (matching the RHS of `Maps.product`)
4. **Direct composition with `TargetReconstruction.Recursion.sourceRecursion` (and `exactStep` / `recursionExists`):**
   - `fullMoment_bound_sourceRecursion`: picks `δ := ε / max 1 (Fintype.card ι)` so a single schedule constant `C ≥ 0` chosen before `N, X, start, Y, I, s` yields `normFullMoment (Y.G s) I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε)` with exact exponent `A.e I + ε` (no `I.card` blowup).
   - `fullMoment_bound_sourceRecursion_at_zero`: `s = 0` specialization (`A.M 0 = 1`), giving pure constant `(bell I.card : ℝ) * (max 1 C) ^ I.card`.
   - `uniform_moment_bound_of_sourceRecursion`: collapses `(bell I.card : ℝ) * (max 1 C) ^ I.card` over finite `ι`.
   - `sourceRecursion_all_bounds_and_moments`: bundles `G, Q, v, z`, `normFullMoment`, and the nonlinear `Maps.product` sum bound under a single constant `C ≥ 0`.
   - `fullMoment_bound_of_triangular`: combines `recursionExists`, `exactStep`, and `fullMoment_bound_sourceRecursion`.
5. **Exact norm rescaling for unnormalized multilinear start vectors:**
   - `ScaledGroup`, `scaleMaps`, `scaleMaps_bounded`, `scaleSolution`
   - `sourceRecursion_weighted`, `fullMoment_bound_sourceRecursion_weighted`, `fullMoment_bound_sourceRecursion_weighted_at_zero`: converts `‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i` (`0 < w i`) into `normFullMoment (Y.G s) I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε) * ∏ i ∈ I, w i` using the exact identity `(∏ i ∈ I, w i)⁻¹ = ∏ J ∈ π.parts, (∏ i ∈ J, w i)⁻¹`.

### `TargetSourceMoments.BareBoundFromRecursion`
- **Row 9 (`TargetBareTransport.bareBound`):**
  - `BareWordRecursionData` (+ `.ofZeroLevel`, `.ofWeighted`)
  - `bareBound_of_recursion : BareWordRecursionData.{u} p N c β mix → TargetBareTransport.bareBound p N c β mix`
  - `rawArray_bounded_of_recursion` (composes with `TargetBareTransport.bounded_of_marked` once `TargetBareTransport.marked` is supplied)
- **Row 8 (`TargetReconstruction.ProductBounds` & `TargetReconstruction.UniformOrder.MarkedOrders`):**
  - `ProductRecursionData` (+ `.ofZeroLevel`) and `ProductRecursionDataWeighted` (requiring `(0, 0) ∈ s i` so vanishing seminorm forces `u i = 0` and hence `latticeCorrelation = 0`)
  - `productBounds_of_recursion`, `productBounds_of_recursion_weighted`
  - `markedOrders_of_recursion`, `markedOrders_of_recursion_weighted` (via `TargetProductBridge.productBounds_iff_markedOrders`)
  - `arrayCore_products_of_recursion`, `bareBound_and_productBounds_of_recursion`, `bareBound_and_markedOrders_of_recursion`

## 4. What Remains Open (Explicit Non-Claims)
This wave does **not** prove Rows 8–9 unconditionally for the target lattice theory. The remaining open obligations are:
1. Constructing the target lattice block-step maps `X : Maps.{u} ι` and proving the single-step estimates `X.Bounded A N_n` for an admissible schedule `A` independent of the cutoff `n` (and of the test functions `u` for Row 8).
2. Proving that finite-cutoff `bareValue` and `latticeCorrelation` admit the stated `Finpartition` cumulant/partition expansions bounded by `B * ∏ J ∈ π.parts, ‖Y.G lvl J‖` (or weighted variant) with reference-level starts `‖start J‖ ≤ A.c₀` (or `A.c₀ * ∏ i ∈ J, w i`) and `n`-independent `B`, `lvl`, `ε`, `A` (and `(m, n, u)`-independent seminorm orders `s` for Row 8).
3. Supplying `Path` and `CenteredRows` to pass from `ProductBounds` to `MarkedOrders`, and supplying `TargetBareTransport.marked` to pass from `bareBound` to `RawArray.Bounded`.

## 5. Verification Results
- **Axioms (`Check183.log`):** `45/45` declarations audited, `0` bad — strictly within `{propext, Classical.choice, Quot.sound}` (includes upstream `sourceRecursion`, `exactStep`, `recursionExists`, and all `42` exported `TargetSourceMoments` theorems/lemmas).
- **Kernel replay (`leanchecker -v --fresh Check183`):**
  - Exit code: `0`
  - Confirmation line: `replaying Check183 with --fresh`
  - Wall clock time: `2421.52s` (`40:21.51`; user `2410.92s`, sys `10.47s`)
  - Peak RSS: `8851544 KB` (~`8.44 GiB`)

## 6. Artifact Paths
- **Remote (`pro5kvrdma4`):** `/data/guoshaoyang/susy-lean-verify-xu21-20261228-0151/target150/work183_srcmom/`
- **Local:** `/Users/guoshaoyang/Desktop/workdir/Ideas/susy-dot-verifications/remote-runs/astra-side-1229-2203/priority/target150/src183/`
  - `TargetSourceMoments/CumulantMoments.lean`
  - `TargetSourceMoments/BareBoundFromRecursion.lean`
  - `Check183.lean`
  - `SOURCE_MOMENTS_SUMMARY.md`
  - `logs/{Check183.log, TargetSourceMoments.CumulantMoments.log, TargetSourceMoments.BareBoundFromRecursion.log, UPSTREAM183.tsv, leanchecker_Check183.log, leanchecker_Check183.time, run183.out, run183.py}`
