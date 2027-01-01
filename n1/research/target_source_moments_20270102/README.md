# Step 14 to Rows 8–9 in Lean 4.32: `SourceRecursion` cumulant moments to `bareBound` and `ProductBounds`

Adjoint overlap, N = 1 SU(2). Relates to
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
[#2496](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2496),
and
[#2872](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2872).
Guo Shaoyang (`guoshaoyang-pku`) is the human operator.

This self-contained Lean 4.32.0 package bridges Step 14
(`TargetReconstruction.Recursion.sourceRecursion`, `#2496`) to **Row 9**
(`TargetBareTransport.bareBound`) and **Row 8**
(`TargetReconstruction.ProductBounds` and
`TargetReconstruction.UniformOrder.MarkedOrders`) of `BareListInputs`
(`#2872`) via exact, closed `Finpartition` cumulant-to-moment theorems
and explicit, non-circular reduction structures. It duplicates **zero**
upstream files: all **1,080** `research/` modules are already on `main`
at `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` (and remain blob-identical
on `6457d3fc8132037e3dad8d0948d18a81dfd57973`), and all **100**
`project/` modules are pinned from `#1639`
(`42f7a7c53f36b457914ee117de7a1a465633b998`) + `OpenAI-chiral-20261115`
(`986dd35e0c0c930b90b0cd5886fb066ff7126be0`).

Verified from source in a **1,183-module** closure on `pro5kvrdma4` with
Lean 4.32.0 (`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, `lean -j1 --trust=0`,
`-DwarningAsError=true` on all 3 local modules, zero warnings, zero
errors).

## Contents

### 1. [`TargetSourceMoments/CumulantMoments.lean`](TargetSourceMoments/CumulantMoments.lean)
Closed combinatorial and analytic bounds over `Finpartition`:

- **Bell numbers & partition identities:** `bell`, `one_le_bell`,
  `card_finpartition_eq_bell`, `finpartition_card_parts_le`,
  `finpartition_parts_nonempty_of_nonempty`, `finpartition_prod_prod_eq`,
  `finpartition_sum_sum_eq`, `finpartition_sum_e_eq`.
- **Full moment sums & normed-space triangle bounds:** `fullMoment`,
  `normFullMoment`, `weightedFullMoment`, `fullMoment_nonneg`,
  `normFullMoment_nonneg`, `weightedFullMoment_eq`,
  `norm_cumulantSum_le`, `norm_cumulantSum_le_one`,
  `norm_weighted_cumulantSum_le`.
- **Both scale conventions:** `prod_le_of_one_le_M`,
  `fullMoment_le_of_one_le_M` (`1 ≤ M`, subadditive/additive `e`),
  `fullMoment_le_of_M_le_one` (`0 < M ≤ 1`, superadditive `e`),
  `schedule_one_le_M`, `schedule_pos_M`, `schedule_M_zero`,
  `fullMoment_le_of_schedule_bound`, `nonlinear_bound_of_schedule_bound`
  (matching the right-hand side of `Maps.product`).
- **Direct composition with `TargetReconstruction.Recursion.sourceRecursion`:**
  `fullMoment_bound_sourceRecursion` picks `δ := ε / max 1 (Fintype.card ι)`
  so a single schedule constant `C ≥ 0` chosen before `(N, X, start, Y, I, s)`
  gives
  `normFullMoment (Y.G s) I ≤ (bell I.card : ℝ) * (max 1 C) ^ I.card * A.M s ^ (A.e I + ε)`
  with sharp exponent `A.e I + ε` (no `I.card` blowup). Also includes
  `fullMoment_bound_sourceRecursion_at_zero` (`s = 0`, `A.M 0 = 1`),
  `uniform_moment_bound_of_sourceRecursion`,
  `sourceRecursion_all_bounds_and_moments`, and
  `fullMoment_bound_of_triangular` (via `recursionExists` and `exactStep`).
- **Weighted norm rescaling (`ScaledGroup`):** `ScaledGroup`,
  `scaleMaps`, `scaleMaps_bounded`, `scaleSolution`,
  `sourceRecursion_weighted`, `fullMoment_bound_sourceRecursion_weighted`,
  and `fullMoment_bound_sourceRecursion_weighted_at_zero` convert
  unnormalized multilinear starts `‖start J‖ ≤ A.c₀ * ∏ i ∈ J, w i`
  (`0 < w i`) via the rescaled norm `‖x‖' := (∏ i ∈ J, w i)⁻¹ * ‖x‖`
  and the exact identity
  `(∏ i ∈ I, w i)⁻¹ = ∏ J ∈ π.parts, (∏ i ∈ J, w i)⁻¹`.

### 2. [`TargetSourceMoments/BareBoundFromRecursion.lean`](TargetSourceMoments/BareBoundFromRecursion.lean)
Wires the moment bounds to the exact upstream Row 8 and Row 9 targets:

- **Row 9 (`TargetBareTransport.bareBound`):**
  `BareWordRecursionData` (plus `.ofZeroLevel` and `.ofWeighted`),
  `bareBound_of_recursion`, and `rawArray_bounded_of_recursion`
  (composing with `TargetBareTransport.bounded_of_marked` once
  `TargetBareTransport.marked` is supplied).
- **Row 8 (`TargetReconstruction.ProductBounds` / `TargetReconstruction.UniformOrder.MarkedOrders`):**
  `ProductRecursionData` (plus `.ofZeroLevel`),
  `ProductRecursionDataWeighted` (requiring `(0, 0) ∈ s i` so a
  vanishing seminorm forces `u i = 0` and hence
  `latticeCorrelation = 0`), `productBounds_of_recursion`,
  `productBounds_of_recursion_weighted`, `markedOrders_of_recursion`,
  `markedOrders_of_recursion_weighted` (via
  `TargetProductBridge.productBounds_iff_markedOrders`),
  `arrayCore_products_of_recursion`,
  `bareBound_and_productBounds_of_recursion`, and
  `bareBound_and_markedOrders_of_recursion`.

### 3. Supporting files
- [`Check.lean`](Check.lean): 17 exact-type checks against upstream
  `sourceRecursion`, `exactStep`, `recursionExists`,
  `TargetBareTransport.bareBound`, `TargetReconstruction.ProductBounds`,
  `TargetProductBridge.productBounds_iff_markedOrders`, and
  `TargetReconstruction.UniformOrder.MarkedOrders` (plus the 45
  `#print axioms` queries injected from `declarations.tsv` by `verify.py`).
- [`declarations.tsv`](declarations.tsv): 45 audited declarations (3
  upstream Step 14 theorems + 42 exported `TargetSourceMoments`
  declarations).
- [`upstream.tsv`](upstream.tsv): pins all 1,180 upstream modules
  (1,080 `research/` + 100 `project/`).
- [`verify.py`](verify.py): self-contained source-integrity,
  closure, compilation, axiom, and `leanchecker` verifier.
- [`SHA256SUMS`](SHA256SUMS): local file manifest.
- [`SOURCE_MOMENTS_SUMMARY.md`](SOURCE_MOMENTS_SUMMARY.md): archived
  wave-183 summary note from the initial `Check183.lean` verification
  pass (retained verbatim; packaged receipts for `Check.lean` are
  recorded below).

## Scope boundaries (what remains open)

This package does **not** prove Rows 8–9 unconditionally for the target
lattice theory, and claims no mass gap, unconditional
`Paper.SuperYangMills`, ledger change, or acceptance credit. The open
obligations remain:

1. Constructing the target lattice block-step maps `X : Maps.{u} ι` and
   proving the single-step estimates `X.Bounded A N_n` for an admissible
   schedule `A` independent of the cutoff `n` (and of test functions `u`
   for Row 8).
2. Proving that finite-cutoff `bareValue` and `latticeCorrelation` admit
   the stated `Finpartition` cumulant/partition expansions bounded by
   `B * ∏ J ∈ π.parts, ‖Y.G lvl J‖` (or the weighted variant) with
   reference-level starts `‖start J‖ ≤ A.c₀` (or
   `A.c₀ * ∏ i ∈ J, w i`) and `n`-independent `B`, `lvl`, `ε`, `A` (and
   `(m, n, u)`-independent seminorm orders `s` for Row 8).
3. Supplying `Path` and `CenteredRows` to pass from `ProductBounds` to
   `MarkedOrders`, and supplying `TargetBareTransport.marked` to pass
   from `bareBound` to `RawArray.Bounded`.

## Upstream provenance (`upstream.tsv`)

All **1,180** upstream entries are pinned without duplicating upstream
source files:

- **1,080 `research/` modules** — pinned to commit
  `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` (column 4 records
  `<commit>:<git-path>`), verified **1,080/1,080** SHA256 matches
  against `143b02dca` and **1,080/1,080** blob-identical on fresh
  `origin/main` (`6457d3fc8132037e3dad8d0948d18a81dfd57973`):
  - `866` `target_reconstruction_20261230`
  - `66` `target_uniform_order_20261231`
  - `61` `target_product_readings_20261231`
  - `41` `target_product_periods_20261231`
  - `11` `target_bare_transport_20270101`
  - `10` `native_referee_source_packet109_20261230`
  - `7` `native_referee_source_packet112_20261230`
  - `5` `overlap_actual_source_20261231`
  - `4` `native_referee_source_packet108_20261230`
  - `4` `native_referee_source_packet110_20261230`
  - `2` `target_label_motion_20270101`
  - `2` `target_product_bridge_20261231`
  - `1` `overlap_step16_lean_20261230`
- **100 `project/` modules** — assembled from `#1639`
  (`42f7a7c53f36b457914ee117de7a1a465633b998`) and upstream
  `OpenAI-chiral-20261115` (`986dd35e0c0c930b90b0cd5886fb066ff7126be0`),
  matching `target_no_aux_root_20261231/upstream.tsv` **100/100**.

## Reproduce

From a clone containing `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` and
`42f7a7c53f36b457914ee117de7a1a465633b998`, set `MATH` to a Mathlib
checkout at `81a5d257c8e410db227a6665ed08f64fea08e997`
(`lake-manifest.json` SHA256
`015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`) with
its binary cache (`lake exe cache get`), and set `LEAN` to Lean 4.32.0
(`8c9756b28d64dab099da31a4c09229a9e6a2ef35`) with `leanchecker`
alongside it:

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_source_moments_20270102"
scratch="$(mktemp -d)"

# 1. Assemble project/ from #1639 + upstream chiral repo
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project

# 2. Extract the 1,080 research/ modules from 143b02dca into research183/
mkdir -p c143 research183
git -C "$repo" archive 143b02dca0fe8ce575dfdce06e28e3d7daddbf3b n1/research | tar -xf - -C c143
PKG="$pkg" python3 -IB -W error - <<'PY'
import os, shutil
from pathlib import Path

pkg = Path(os.environ["PKG"])
c143 = Path("c143")
out = Path("research183")
for line in (pkg / "upstream.tsv").read_text().splitlines():
    _, _, upath, origin = line.split("\t")
    if not upath.startswith("research/"):
        continue
    _, git_path = origin.split(":", 1)
    dst = out / upath.split("/", 1)[1]
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(c143 / git_path, dst)
PY

# 3. Verify sources and build (stock)
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research183
python3 -IB -W error "$pkg/verify.py" --project project --research research183 \
  --mathlib "$MATH" --lean "$LEAN" --jobs 80 --out exact183
```

For the explicit-entry build with full transitive `--fresh` kernel
replay in a single run, pass
`--out proof183 --explicit-entries --fresh`.

## Verified receipts

Local manifest pins (`shasum -a 256 -c SHA256SUMS` PASS):

| File | SHA256 |
| --- | --- |
| `SHA256SUMS` (`MANIFEST`) | `69abaa00788b1e86e9242e90abde858d4bdbb8132181010239ba86e935377c5b` |
| `TargetSourceMoments/CumulantMoments.lean` | `7919c194fb620decbf324e98648dc48e61d6906c381ed11f8c9634e3cf700e89` |
| `TargetSourceMoments/BareBoundFromRecursion.lean` | `452eacbe8effb7b5fcd594efda4e03c128cb9cd055e477b5f97a8de7bfa0e808` |
| `Check.lean` | `f24f72b10c686497a9540384c5efef46c29dc537b120e925bce3c588599ecef2` |
| `declarations.tsv` | `283c99a0c02e528a75719fd88c2ec93b2959ff511dc5fc96e82729ab35a1db64` |
| `upstream.tsv` | `00af890d0237c358f13d8584fb446c6df8ca28e3a40f65a1225155d630099a2c` |
| `verify.py` | `123b34bfba2f343de937d8f263d72b4720092ef6eb74a521e5545a6459b61208` |
| `SOURCE_MOMENTS_SUMMARY.md` | `71da08d5348376ef2bbc9c95fc609a329ec5e9a729d0d7fc679fafddeffb905c` |

Remote verification on `pro5kvrdma4` (Lean 4.32.0 `8c9756b28d64`,
`lean -j1 --trust=0`, `-DautoImplicit=false` on `Paper.*`/`YM.*`,
`-DwarningAsError=true` on all 3 local modules, `0`-byte warning logs on
both `TargetSourceMoments` modules, comment-stripped forbidden-token scan
`0` hits across all 3 `.lean` files, **17** exact-type checks, **45/45**
axiom queries strictly within `{propext, Classical.choice, Quot.sound}`):

- **Stock build (`exact183`):** passed in `11:16.15` wall clock
  (`--jobs 80`, exit `0`, max RSS `7171488` KiB, local replay
  `TargetSourceMoments` + `Check` PASS; `exact183/SHA256SUMS` SHA256
  `4f843123441e3f719e32d99fca3f66400f965139a396f1f92452851dc2fb049b`).
  Unmodified upstream `Paper.TargetTests` (source SHA256
  `d689d1cc61489a05737be90880169860b60d92898ed5670b51a2a04a3ac0910a`)
  emitted `108` recoverable simplifier diagnostics
  (`Lean.Expr.appArg!` / `appFn!`) and passed
  `leanchecker -v Paper.TargetTests`.
- **Standalone `--fresh` kernel replay (`kernel-exact183`):**
  `leanchecker -v --fresh Check` passed in `40:54.49` wall clock
  (exit `0`, max RSS `8852296` KiB, `replaying Check with --fresh`;
  `RECEIPT` SHA256
  `7eeefa443556f5ad1a7548b9d580e57aa4ac0686c05f5a16c86113364d744505`).
- **Explicit-entry build + `--fresh` kernel replay (`proof183 --explicit-entries --fresh`):**
  passed in `52:03.67` wall clock (`--jobs 80`, exit `0`, max RSS
  `8848360` KiB, `0` panic diagnostics on `Paper.TargetTests` with
  explicit-entry source SHA256
  `0416f2d1e63959f1ba9b2e807162cb2ac1aef8f6a124fb8b5a1e28706d6ae712`
  confined to the scratch build tree, `replaying Check with --fresh`;
  `proof183/SHA256SUMS` SHA256
  `ea6bfebc65c9993b3ea16d33b2f6ed24495967355c0b768143fd97f626b214bb`).
- **Joint pipeline wall clock:** `3136s` (`52m16s`,
  `2027-01-02T04:47:49+08:00` to `2027-01-02T05:40:05+08:00`,
  `JOINT183 PASS: matched 3 local oleans, 1182/1183 closure oleans`).
- **Byte-identical `.olean` objects across `exact183` and `proof183`:**
  - **3/3** local `.olean`s:
    - `TargetSourceMoments/CumulantMoments.olean`:
      `3a6a515ba57018223947708a5fe8552f37715c68ff161a25c86c5d1e7b159951`
    - `TargetSourceMoments/BareBoundFromRecursion.olean`:
      `2ff73be2ae69d14e8176658ff42865ab80aec299def4690fd6fdc1f94fe7dfcd`
    - `Check.olean`:
      `71b2eb7df9d1a831eafbb6bbd56b7f7c1ad162ac00ad217a0cd4c03b68150c55`
  - **1,182/1,183** closure `.olean`s; sole difference is
    `Paper/TargetTests.olean` (stock
    `a5c81bbe9394614fe3eaca5c0203037efce2164a9fef85f2a8fcb02cb64a6307`
    vs explicit-entry
    `ec4d0857f8eaa5aca4867650d2f88b488a5e63ba8845aceaf59862b3bb886851`).
