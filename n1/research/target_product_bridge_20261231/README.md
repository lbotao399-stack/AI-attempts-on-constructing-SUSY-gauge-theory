# Step 16 in Lean: Product-inputs bridge for #2474 (arbitrary schedules, MarkedOrders, bare centred derivative)

Adjoint overlap, N = 1 SU(2). [Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Guo Shaoyang (guoshaoyang-pku) is the human operator. This Lean 4.32
package stacks directly on
[#2474](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2474)
(`ce1e044d95d4308c134fb5efb57f04cf1ebc1870`, `work/product-inputs-20261231`,
which already incorporates
[#2431](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2431),
[#2419](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2419),
and [#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358)),
uses the frozen adjoint overlap project from
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`), directly addresses all three
points of Hope7Happiness's review on
[#2465](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2465),
and was verified and packaged with Gemini on `pro5kvrdma6`.

## Result

This package builds a strict Lean 4.32.0 reduction bridge
(`TargetProductBridge.*`, zero dependency on `TargetProductAtlas`,
`TargetCellBounds`, or `TargetExactClauses`) routing directly into
[#2474](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2474)'s
`TargetReconstruction.rootFromProducts` and
`TargetReconstruction.ArrayCore.root` without altering the lattice law,
field ordering, parity blocks, or continuum target. It directly answers
all three review points raised by Hope7Happiness on
[#2465](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2465):

1. **4× Wilson coupling fix and arbitrary Step 13 schedule as primary theorem (`CorrectedSchedule.lean`)**:
   In `Paper/Target.lean` (`wilsonWeight`), the plaquette weight is
   `exp (β / 2 * tr U_p)` with `β = 4 / g²`. For 4D N = 1 SU(2) SYM
   (`b₀ = 3 C₂(SU(2)) = 6`), `1 / g² ~ (12 / (4π)²) log(1/a) = (3 / (4π²)) log(1/a)`,
   so `β = 4 / g² ~ 4 * (12 / (4π)²) log(1/a) = (3 / π²) log(1/a)`.
   [CorrectedSchedule.lean](TargetProductBridge/CorrectedSchedule.lean):
   - Defines `correctedStep13Coupling d N m n := (3 / Real.pi ^ 2) * Real.log (fixedSpacing d N m n)⁻¹`,
     proves `four_mul_invGsq_coeff : (4 : ℝ) * (12 / (4 * Real.pi) ^ 2) = 3 / Real.pi ^ 2`,
     `correctedStep13Coupling_eq_four_mul_invGsq`, and
     `tendsto_correctedStep13Coupling`, and also proves
     `tendsto_twoLoopStep13Coupling` for 2-loop schedules
     `(3 / π²) log(1/a) + c₂ log(log(1/a))` for arbitrary `c₂ : ℝ`.
   - Makes **`ArbitrarySchedule`** / `arbitrary_centered_schedule` (and
     `ArbitrarySchedule.thin`, `superYangMills_of_reducedCoreInputs` over
     arbitrary `P : Energy.Partitions`, and
     `superYangMills_of_arbitrarySchedule_array` over arbitrary
     `S : ArbitrarySchedule`) the **primary** theorems — accepting **any**
     diverging fitted Step 13 coupling sequence `β` (including 1-loop,
     2-loop `log log`, or complex-continued `(P.b _ _ δ).re`), while
     keeping `correctedStep13Schedule` / `correctedStep13_choice_example : Nonempty ArbitrarySchedule`
     strictly as a choice-existence witness.
   - **Superseded lines in `#2402` / `#2465` (untouched to preserve replay receipts)**:
     [#2402](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2402)
     (`target_exact_clauses_20261231`) and
     [#2465](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2465)
     (`target_open_bridge_20261231`) are intentionally left untouched so
     their pinned `SHA256SUMS` and kernel replay receipts remain intact.
     The exact superseded locations are:
     - `TargetExactClauses/Step13Schedule.lean` **L32–34** (`step13Coupling`
       used `(12 / (4 * Real.pi) ^ 2)` instead of `(3 / Real.pi ^ 2)`) and
       **L65** (`tendsto_step13Coupling` positivity constant);
     - `TargetOpenBridge/ChoiceSchedule.lean` **L86** (`step13Beta` docstring).
2. **`#2474` `ProductBounds ↔ MarkedOrders` alone (`ProductsFromMarked.lean`)**:
   [ProductsFromMarked.lean](TargetProductBridge/ProductsFromMarked.lean)
   proves `productBounds_iff_productEstimates` and, given `Path` +
   `CenteredRows`, the exact equivalence
   `productBounds_iff_markedOrders : ProductBounds c p N β Z ↔ MarkedOrders P`
   (together with `productBounds_of_markedOrders`,
   `arrayCore_products_of_markedOrders`, and
   `partitions_productBounds_of_markedOrders`) via
   [#2358](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2358)'s
   `marked_orders_iff`. Discharging `#2474`'s `ProductBounds` therefore
   needs **no `EvenComparison`**, **no `ActualTwoVectorRP`**, and **no
   cutoff subsequence thinning** (`k = 0`, `k = 1`, and odd-parity words
   are handled automatically by `marked_orders_iff`, leaving only
   even-parity `k ≥ 2` words).
3. **Centred-difference `LowerLaws.derivative` on bare labels only (`BareDerivative.lean`)**:
   [BareDerivative.lean](TargetProductBridge/BareDerivative.lean) avoids
   `RawDifference` on `Z`-renormalized target fields by stating
   `BareCentralDiff p N mix` purely on **bare labels `Bare`** (before
   `X` is constructed):
   - Constructs the explicit two-sided inverse `shiftInv N μ` of
     `OneSite.shift N μ` (`shift_shiftInv`, `shiftInv_shift`,
     `shift_injective`).
   - Proves symmetric Schwartz centred-difference convergence
     (`centralDiffQuot_seminorm_bound`, `tendsto_centralDiffQuot`) and
     exact finite-lattice summation by parts (`siteFields_central_difference`,
     `rawArray_bare_central_difference`, `cutoff_limit_bare_centralDiff`).
   - Transfers the derivative identity from bare labels `ι v` to **every**
     raw/target label `r = X.b u + ι v` via
     [#2419](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2419)'s
     `NullReference X ι c β ref` (already a clause of `#2474`'s
     `ArrayCore`) in `cutoff_limit_all_via_nullReference`.
   - Passes through `PeriodLimit` and the continuum quotient `π`
     (`period_limit_derivative_of_bareCentralDiff`,
     `limitData_derivative_of_bareCentralDiff`) using only
     `bare_diff_proj : ∀ μ (v : Bare), π (ι (hD.D μ v)) = d μ (π (ι v))`
     and `ref_diff_compat : ∀ μ u, d μ (π (X.b u)) = d μ (π (ι (ref u)))`,
     discharging `LowerLaws.derivative`.
4. **Master routing into `#2474` (`ProductBridgeRoot.lean`)**:
   [ProductBridgeRoot.lean](TargetProductBridge/ProductBridgeRoot.lean)
   defines `ReducedLowerLaws`, `BareReducedLimitData`, `ReducedArrayCore`,
   and `ReducedCoreInputs`, assembles exact `#2474` `CoreInputs fun a => a.Products`
   (`ReducedCoreInputs.toCoreInputs`) and `ArrayCore` / `ArrayCore.Products`
   (`ReducedArrayCore.toArrayCore`, `ReducedArrayCore.toProducts`), and
   routes directly into `#2474`'s `TargetReconstruction.rootFromProducts`
   and `TargetReconstruction.ArrayCore.root`:
   - `superYangMills_of_reducedCoreInputs : AuxiliaryPositive → Nonempty ReducedCoreInputs → Paper.SuperYangMills`
   - `superYangMills_of_arbitrarySchedule_array : AuxiliaryPositive → (S : ArbitrarySchedule) → Tendsto e atTop (𝓝 0) → ReducedArrayCore ... → Paper.SuperYangMills`

| Module | Lines | Checked headline entries in `Check.lean` | Declarations in `declarations.tsv` |
| --- | ---: | --- | ---: |
| [CorrectedSchedule.lean](TargetProductBridge/CorrectedSchedule.lean) | 361 | `four_mul_invGsq_coeff`, `correctedStep13Coupling_eq_four_mul_invGsq`, `tendsto_correctedStep13Coupling`, `tendsto_twoLoopStep13Coupling`, `arbitrary_centered_schedule`, `ArbitrarySchedule.thin`, `correctedStep13_choice_example` (7) | 31 |
| [ProductsFromMarked.lean](TargetProductBridge/ProductsFromMarked.lean) | 142 | `productBounds_of_productEstimates`, `productBounds_iff_productEstimates`, `productBounds_of_markedOrders`, `productBounds_iff_markedOrders`, `arrayCore_products_of_markedOrders`, `partitions_productBounds_of_markedOrders` (6) | 8 |
| [BareDerivative.lean](TargetProductBridge/BareDerivative.lean) | 1,730 | `centralDiffQuot_seminorm_bound`, `tendsto_centralDiffQuot`, `siteFields_central_difference`, `rawArray_bare_central_difference`, `cutoff_limit_bare_centralDiff`, `cutoff_limit_all_via_nullReference`, `period_limit_derivative_of_bareCentralDiff`, `limitData_derivative_of_bareCentralDiff` (8) | 32 |
| [ProductBridgeRoot.lean](TargetProductBridge/ProductBridgeRoot.lean) | 316 | `superYangMills_of_reducedCoreInputs`, `superYangMills_of_arbitrarySchedule_array`, `ReducedCoreInputs.toCoreInputs`, `ReducedArrayCore.toArrayCore`, `ReducedArrayCore.toProducts` (5) | 10 |

See the [external client](Check.lean) (285 lines) for all **26** checked
headline theorem/constructor signatures and
[declarations.tsv](declarations.tsv) for all **81** exported declarations
checked for axioms.

### Clause-by-clause reduction: `#2474 CoreInputs fun a => a.Products` → `ReducedCoreInputs`

| `#2474` Clause | Status in `TargetProductBridge` | Disposition |
| --- | --- | --- |
| Schedule choices (`cutoff`, `period`, `periods`, `cells`, `sites`, `coupling`, `blocks`, `even`) | **Discharged / Parameterized** | `arbitrary_centered_schedule` accepts any diverging `β` (1-loop, 2-loop `log log`, fitted `P.b`); `correctedStep13_choice_example` witnesses existence with `β = (3/π²) log(1/a)` and `Even (tiledSize B M m n)`. |
| `ArrayCore.Products.2` (`ProductBounds`) | **Reduced to `MarkedOrders` alone** | Exact equivalence `ProductBounds ↔ MarkedOrders` (`productBounds_iff_markedOrders`) given `Path` + `CenteredRows`; **no `EvenComparison`, no `ActualTwoVectorRP`, no cutoff thinning**; only even-parity `k ≥ 2` words remain. |
| `LimitData.laws.derivative` | **Discharged on bare labels only** | Replaced by `BareCentralDiff p N mix` on `Bare` only + algebraic `bare_diff_proj` and `ref_diff_compat`, transferred to target labels via `#2419`'s already-present `NullReference`. |
| `AuxiliaryPositive` | **Genuinely open (preserved verbatim)** | External hypothesis passed straight to `TargetReconstruction.rootFromProducts` / `ArrayCore.root`. |
| `P.Estimates` (`size`, `twist`, `small`, `coupling`, `rate`, `shift`, `scalar`, `sign`, `weak`) | **Genuinely open (preserved verbatim)** | Kept untouched in `ReducedCoreInputs.estimates`. |
| `ArrayCore`: `words`, `null`, `comparison`, `many`, `energy` | **Genuinely open (preserved verbatim)** | Kept untouched in `ReducedArrayCore` (with `energy` target weakened from `LimitData` to `BareReducedLimitData`). |
| `ReducedLowerLaws` (`conserved`, `w_ne`, `upper`, `lower`), `algebra`, `variation`, `labels`, `flux`, `interaction` | **Genuinely open (preserved verbatim)** | Kept untouched in `BareReducedLimitData` / `ReducedLowerLaws` and routed straight into `TargetReconstruction.rootFromProducts`. |

### Scope and limitations

This is a **conditional** structural reduction bridge routing directly
into [#2474](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2474)'s
`TargetReconstruction.rootFromProducts` and
`TargetReconstruction.ArrayCore.root`. It makes **no claim** of an
unconditional construction, completion of
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
mass gap, score change, or acceptance ledger update. In particular,
`AuxiliaryPositive`, `P.Estimates`, `words`, `null`, `comparison`,
`many`, `energy`, `ReducedLowerLaws`, `algebra`, `variation`, `labels`,
`flux`, and `interaction` — together with `MarkedOrders`, `CenteredRows`,
`BareCentralDiff`, `bare_diff_proj`, `ref_diff_compat`, and the
remaining `BareReducedLimitData` fields — remain open inputs.

## Reproduce

All 1,059 `research/` modules pinned in [upstream.tsv](upstream.tsv) are
already present verbatim in this branch's `#2474` base tree
(`ce1e044d95d4308c134fb5efb57f04cf1ebc1870`), and the 100 `project/`
modules come from the frozen adjoint overlap project in
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
(`42f7a7c53f36b457914ee117de7a1a465633b998`, upstream chiral repo
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`).

From a checkout of this branch (with `42f7a7c53f36b457914ee117de7a1a465633b998`
fetched), use Bash and a fresh scratch directory. Set `MATH` to a Mathlib
checkout at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`). Set `LEAN` to the absolute path
to Lean 4.32.0 (`8c9756b28d64`) with `leanchecker` alongside it.

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_product_bridge_20261231"
scratch="$(mktemp -d)"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research "$repo"
python3 -IB -W error "$pkg/verify.py" --project project --research "$repo" \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact177
```

For the explicit-entry diagnostic build with full transitive `--fresh`
kernel replay in a single run, pass `--out proof177 --explicit-entries --fresh`.

### Verified receipts

[verify.py](verify.py) hashes the [local inventory](SHA256SUMS)
(`MANIFEST` SHA256
`7f0ff8896cfedcbbed33e5e8664091fec505c4d4bc685f6ddf9f71ef2e1e34fd`) and
[1,159 upstream inputs](upstream.tsv) (`1,059` `#2474` `research/`
modules — `860` in `target_reconstruction_20261230`, `66` in
`target_uniform_order_20261231`, `61` in
`target_product_readings_20261231`, `41` in
`target_product_periods_20261231`, `10` in
`native_referee_source_packet109_20261230`, `7` in
`native_referee_source_packet112_20261230`, `5` in
`overlap_actual_source_20261231`, `4` in
`native_referee_source_packet108_20261230`, `4` in
`native_referee_source_packet110_20261230`, and `1` in
`overlap_step16_lean_20261230` — plus `100` assembled `project/` modules:
`37` `Paper.*` and `63` `YM.*`), checks the exact **1,164-module**
self-contained from-source root closure of `Check`, and compiles every
module in a fresh output directory with `lean -j1 --trust=0`,
`-DautoImplicit=false` on `Paper.*`/`YM.*`, and `-DwarningAsError=true`
on all 5 local modules (the 4 `TargetProductBridge.*` modules and `Check`).

- **Inventory**: **1,164-module** self-contained from-source closure
  (`5` local strict `-DwarningAsError=true` modules + `1,059` `#2474`
  `research/` modules + `100` `project/*`), **26 client headline checks**
  in [Check.lean](Check.lean), **81/81 axiom queries** in
  [declarations.tsv](declarations.tsv) strictly within
  `{propext, Classical.choice, Quot.sound}`.
- **Stock build (`exact177`)**: passed in `6:37.73` wall clock
  (`--jobs 160` on `pro5kvrdma6`, exit 0, local replay PASS;
  `exact177/SHA256SUMS` SHA256
  `ebff8797f9f7da422e5525404b10de1b4dfbb7a582fb72d15f41c7977404cb67`). The
  unmodified upstream `Paper.TargetTests` emitted the same 108
  recoverable simplifier diagnostics (`Lean.Expr.appArg!` / `appFn!`)
  and passed `leanchecker -v Paper.TargetTests` with
  `LEAN_ABORT_ON_PANIC=1`.
- **Standalone `--fresh` kernel replay (`kernel-exact177`)**:
  `leanchecker -v --fresh Check` with `LEAN_ABORT_ON_PANIC=1` passed in
  `22:20.38` wall clock (exit 0, `replaying Check with --fresh`, zero
  `PANIC`/`error:`/`sorry`; `RECEIPT` SHA256
  `a80525ab94aeb38ac5addb87cc735ed3130292b4da918c7a4e9f7514f727c813`,
  `Check.olean` SHA256
  `902c68c7560e95feff073aa549b6150cab7c95127e3f71d073690a49079a9e1e`).
- **Explicit-entry build + `--fresh` kernel replay (`proof177 --explicit-entries --fresh`)**:
  rebuilt all 1,164 modules with `--explicit-entries --fresh` (confining
  the two explicit-entry `simp` rewrites in `Paper.TargetTests` to the
  temporary scratch tree) with `LEAN_ABORT_ON_PANIC=1`, zero panic
  diagnostics, and full transitive `--fresh` kernel replay passing in
  `29:35.34` wall clock (`--jobs 160`, exit 0; `proof177/SHA256SUMS`
  SHA256 `6e718528c0b15d82dbea33878906bd9971256bab71bcc827b916f8f9fd22fbc4`).
- **Object equivalence**: all **5/5** local `.olean` objects (and
  `1,163/1,164` closure `.olean` objects, all except the modified
  `Paper/TargetTests.olean`) matched byte-for-byte between `exact177`
  and `proof177`:
  - `Check.olean` `902c68c7560e95feff073aa549b6150cab7c95127e3f71d073690a49079a9e1e`
  - `TargetProductBridge/BareDerivative.olean` `83f9a05e74e1fa2340a6d79e3c3298bb54ff8a23a699851c4c33df2a2049fc13`
  - `TargetProductBridge/CorrectedSchedule.olean` `e3feb183266fdc8f0b5553c20aa28446a74b976b84ed27aacb1c4e701d659ccd`
  - `TargetProductBridge/ProductBridgeRoot.olean` `939f0a68c549317f4f0a7c2d1bdfca5a76c01e7ede2d840d3bdf790ad51dab62`
  - `TargetProductBridge/ProductsFromMarked.olean` `87fbb18a35f7826799c4394e4402b1d8fa3b1f36d667a4b63508da5f693728bc`
