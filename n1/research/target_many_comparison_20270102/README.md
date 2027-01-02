# Rows 10–12 in Lean 4.32: non-circular reductions for `probes`, `WordComparison`, and `many`

Adjoint overlap, N = 1 SU(2). Relates to
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
`#2589`, and
[#2872](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2872).
Guo Shaoyang (`guoshaoyang-pku`) is the human operator.

This self-contained Lean 4.32.0 package provides closed, non-circular
reductions for **Rows 10–12** against exact upstream definitions on
`origin/main` (`3bb2a6dbb24a135afebacba0242efada119c80d9`, verified
blob-identical on `102299a46c5f9229da0bd727ad5167659c4b3aea`):

- **Row 12 (`many`):** `TargetBareTransport.many`,
  `TargetReconstruction.OneArray.many`, `RawArray.Laws.many`
- **Row 11 (`comparison`, `#2589`):**
  `TargetReconstruction.RawArray.WordComparison` composed with
  `reflectionFromWords` and
  `TargetAuxiliaryPositive.auxiliaryPositive_proved`
- **Row 10 (`probes`):** `TargetBareTransport.probes` (26 forward-face
  probes) composed with `probes_iff`, `null_of_slots`, and
  `bounded_of_marked`

It duplicates **zero** upstream files: all **1,146** `research/`
modules are already on `main` at
`3bb2a6dbb24a135afebacba0242efada119c80d9` (and remain **1,146/1,146**
blob-identical on `102299a46c5f9229da0bd727ad5167659c4b3aea`), and all
**100** `project/` modules are pinned from `#1639`
(`42f7a7c53f36b457914ee117de7a1a465633b998`) +
`OpenAI-chiral-20261115` (`986dd35e0c0c930b90b0cd5886fb066ff7126be0`).

Verified from source in a **1,250-module** closure (`4` local +
`1,146` `research/` + `100` `project/`) on `pro5kvrdma4` with
Lean 4.32.0 (`8c9756b28d64dab099da31a4c09229a9e6a2ef35`,
`lean -j1 --trust=0`, `-DautoImplicit=false` on `Paper.*`/`YM.*`,
`-DwarningAsError=true` on all 4 local modules, zero warnings on all 3
library modules, zero errors).

## Contents

### 1. Row 12 — [`TargetManyComparison/ManyFromChessboard.lean`](TargetManyComparison/ManyFromChessboard.lean)
14 exported theorems deriving `TargetBareTransport.many p T` (and
bridging into `OneArray.many` and `RawArray.Bounded`):

- **Separate-constant & single-seminorm helpers:** `many_of_split_const`
  (`C = max C₀ C₁`), `many_of_chessboard_bound`, and
  `many_of_single_seminorm_chessboard` (upgrades
  `SchwartzMap.seminorm ℂ 0 j` to
  `(Finset.range (j + 1)).sup (SchwartzMap.seminorm ℂ 0)`).
- **`TargetCellBounds.Realization` & `bareLimit` bridges:**
  `many_of_cell_realizations`, `many_of_bareLimit_chessboard`, and
  `many_of_bareLimit_realizations` pass uniform finite-cutoff bounds
  through `TargetReconstruction.Cells.Realization.bound` and
  `TargetBareTransport.bareLimit`.
- **Exact Bell-number bound & honest `SourceRecursion` exposure:**
  - `bell_le_factorial : ∀ n, bell n ≤ n.factorial` (closed
    combinatorial proof via injective encoding of `Finpartition` of
    `Fin (n + 1)` into `Σ S : Finset (Fin n), Finpartition S` and
    `TargetSourceMoments.card_finpartition_eq_bell`).
  - `sourceRecursion_fixed_length_bound`: direct invocation of
    `TargetSourceMoments.fullMoment_bound_sourceRecursion_weighted` at
    fixed word length `k` and admissible schedule `A`.
  - **`bell_many_of_sourceRecursion_weighted`:** **explicitly exposes
    `(bell w.length : ℝ)`** in the conclusion without hiding or
    discarding it. For unconstrained word length `k ≲ (p m / ε)^4`
    permitted only by torus packing, `bell k ~ (k / log k)^k` carries a
    `(p m / ε)^4 log(p m)` term in the exponent and is **not** bounded
    by `exp(C * p m ^ 4) * (C / ε ^ K)^k`.
  - `many_of_sourceRecursion_factorial_weighted`: proves exact
    `TargetBareTransport.many p T` under an explicit
    `1 / w.length.factorial` normalization in the connected expansion
    (cancelled by `bell_le_factorial`).
  - `many_of_sourceRecursion_compensated`: proves exact
    `TargetBareTransport.many p T` under an explicit geometric-in-length
    moment bound replacing `bell w.length`.
- **Upstream `OneArray.many` bridges:** `many_and_bounded_of_bare`,
  `oneArray_many_of_bareLimit_chessboard`, and
  `oneArray_many_of_bareLimit_realizations`.

### 2. Row 11 — [`TargetManyComparison/WordComparisonFromBlocks.lean`](TargetManyComparison/WordComparisonFromBlocks.lean)
9 exported theorems decomposing
`TargetReconstruction.RawArray.WordComparison` (`#2589`) into the
explicit Step 5 error blocks of
`TargetReconstruction/Statements/ComparedWords.lean`:

- **Algebraic helpers:**
  - `normalized_diff_le_of_lower_bound`:
    `‖N₁ / Z₁ - N₂ / Z₂‖ ≤ (η₁ + η₂ * K) / δ`, explicitly isolating the
    bounded-deficit physical partition-function lower bound
    `0 < δ ≤ ‖Z₁‖`.
  - `auxParams_of_centered_mass`: `0 ≤ s → 0 ≤ 2 * s` and
    `|m| < 1 → 1 - m ≠ 0` (for `u = 2 * s`, `M = m / (1 - m)`).
- **Explicit non-circular decompositions of `RawArray.WordComparison`:**
  - `WordComparisonBlocks` / `wordComparison_of_blocks`: five Step 5
    blocks — (1) literal-to-depth-`t` physical word difference
    (`≤ ε / 3`), (2) depth-`t` physical-to-auxiliary comparison
    (`≤ ε / 3`), (3) plane shift (`-a/2 → 0`), reflected forward
    plaquette, and `mix`-adjoint commutation error (`≤ ε / 3`),
    (4) `∀ i, InPast (W t n (w i))`, and (5) `0 ≤ u t n`.
  - `WordComparisonRateBlocks` / `wordComparison_of_rate_blocks`:
    fixed-`t` cutoff convergence (`n → ∞`) with vanishing depth rates
    `r₁ t → 0`, `r₃ t → 0`.
  - `WordComparisonPartitionBlocks` /
    `wordComparison_of_partition_blocks`: separates `δ ≤ ‖Z_phys‖`,
    `‖Z_phys - Z_aux‖ ≤ η`, and `‖N_phys - N_aux‖ ≤ η` inside Block 2.
  - `wordComparison_of_exists_mirror_blocks`: single-mirror convenience
    variant transferred to all `IsMirror θ` via `IsMirror.unique`.
- **End-to-end reflection-positivity composition:**
  `reflection_of_wordComparisonBlocks`, `reflection_of_rate_blocks`, and
  `reflection_of_partition_blocks` compose with
  `TargetReconstruction.reflectionFromWords` and the already-proved
  `TargetAuxiliaryPositive.auxiliaryPositive_proved` to yield reflection
  positivity of every cutoff limit at period `p m`.

### 3. Row 10 — [`TargetManyComparison/ProbesFromDefects.lean`](TargetManyComparison/ProbesFromDefects.lean)
11 exported theorems reducing the 26 forward-face probes
(`TargetBareTransport.probes`):

- **Structural & linearity helpers:**
  - `card_probes_eq_26`: confirms
    `Fintype.card TargetLabelMotion.Index = 26`.
  - `separate_drop_slot`: dropping one slot preserves `Separate d`.
  - `probe_slot_split`: exact finite-cutoff linearity identity (via
    `TargetBareTransport.physical_row`) splitting
    `(unit l, -ref (faces (unit l)))` into `(unit l, -g)` plus
    `(0, g - ref (faces (unit l)))`.
- **Non-circular reductions to `TargetBareTransport.probes`:**
  `probes_of_defect_and_bareBound`,
  `probes_of_nonneg_defect_and_bareBound`,
  `probes_of_bare_face_defect` (3-term split at `g n : Bare`),
  `probes_of_bare_face_limit`,
  `probes_of_uniform_face_defect_bound`,
  `probes_of_sourceRecursion_and_defect` (wired directly to
  `TargetSourceMoments.bareBound_of_recursion`), and
  `probes_of_subseq_face_defect` (subsequence-to-full-cutoff via
  `TargetBareTransport.full_test`).
- **Downstream composition:** `marked_and_null_and_bounded_of_probes`
  combines `probes_iff`, `marked_iff`, `null_of_slots`, and
  `bounded_of_marked` to obtain `marked`, `NullReference`, and
  `RawArray.Bounded` for `ref.comp faces`.

### 4. Supporting files
- [`Check.lean`](Check.lean): 10 exact-type `example` checks against
  `TargetBareTransport.many`, `OneArray.many`, `RawArray.Laws.many`,
  `RawArray.WordComparison`, `reflectionFromWords` +
  `AuxiliaryPositive`, and `TargetBareTransport.probes` (plus the 34
  `#print axioms` queries injected from `declarations.tsv` by
  `verify.py`).
- [`declarations.tsv`](declarations.tsv): 34 audited exported theorems
  (`14` in `ManyFromChessboard`, `9` in `WordComparisonFromBlocks`,
  `11` in `ProbesFromDefects`).
- [`upstream.tsv`](upstream.tsv): pins all 1,246 upstream modules
  (`1,146` `research/` + `100` `project/`).
- [`verify.py`](verify.py): self-contained source-integrity, closure,
  compilation, axiom, and `leanchecker` verifier.
- [`SHA256SUMS`](SHA256SUMS): local manifest of the 6 verified package
  files.
- [`MANY_COMP_SUMMARY.md`](MANY_COMP_SUMMARY.md): archived preliminary
  Wave 185 summary note from the earlier `Check185.lean` / 1,247-module
  draft run (retained verbatim; final 1,250-module `public185` /
  `Check.lean` receipts are recorded below).

## Honest scope boundaries (no physical estimate closed; zero circularity)

This package proves **zero** physical lattice estimates and claims no
mass gap, unconditional `Paper.SuperYangMills`, ledger change
(`n1/milestones/ledger.json`), or acceptance credit. No rotations,
forward cone, `LimitData`, or single-field factorization
`D(FG) = D(F) D(G)` are assumed. No hypothesis invokes `many`,
`WordComparison`, `marked`, or `probes` circularly. Comment-stripped
forbidden-token scan (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`,
`partial`, `native_decide`) across all 4 local `.lean` files finds
**0** hits.

Open physical obligations kept explicitly as hypotheses:

- **Row 12 (`many`):** constructing uniform-in-`(m, n, ε, w)`
  chessboard / `TargetReconstruction.Cells.Realization` witnesses for
  finite-cutoff `bareValue` (including the nonlocal overlap action /
  two-vector reflection positivity gap). On the `TargetSourceMoments`
  route, constructing uniform block-step maps `X` with `X.Bounded A N_n`
  and controlling the `bell w.length` partition sum (explicitly exposed
  in `bell_many_of_sourceRecursion_weighted`).
- **Row 11 (`WordComparison`, `#2589`):** constructing the actual
  averaged whole-word observables `W t n w` (lying in `InPast` for large
  `t` and eventually all `n`), proving the literal-to-depth-`t` physical
  word difference bound, proving the auxiliary flow start/fit and
  normalized integral difference bound (including bounded-deficit
  `δ ≤ ‖Z_phys‖`), and proving the plane-shift (`-a/2 → 0`) / reflected
  plaquette / `mix`-adjoint commutation bound.
- **Row 10 (`probes`):** proving that the 26 finite-cutoff
  single-insertion forward-face defect norms `(unit l, -g n)` vanish
  relative to spectator words as `n → ∞`, that spectator replacement on
  `(0, g n - ref (faces (unit l)))` vanishes, and that the pure-bare
  face-minus-reference `bareValue` vanishes along the cutoff limit.

## Upstream provenance (`upstream.tsv`)

All **1,246** upstream entries are pinned without duplicating upstream
source files:

- **1,146 `research/` modules** — pinned to commit
  `3bb2a6dbb24a135afebacba0242efada119c80d9` (column 4 records
  `<commit>:<git-path>`), verified **1,146/1,146** SHA256 matches via
  `git cat-file --batch` against
  `3bb2a6dbb24a135afebacba0242efada119c80d9` and **1,146/1,146**
  blob-identical on fresh `origin/main`
  (`102299a46c5f9229da0bd727ad5167659c4b3aea`):
  - `870` `target_reconstruction_20261230`
  - `66` `target_uniform_order_20261231`
  - `61` `target_product_readings_20261231`
  - `41` `target_product_periods_20261231`
  - `23` `target_auxiliary_positive_20261231`
  - `22` `target_cell_bounds_20261231`
  - `17` `target_bare_transport_20270101`
  - `11` `target_label_motion_20270101`
  - `10` `native_referee_source_packet109_20261230`
  - `7` `native_referee_source_packet112_20261230`
  - `5` `overlap_actual_source_20261231`
  - `4` `native_referee_source_packet108_20261230`
  - `4` `native_referee_source_packet110_20261230`
  - `2` `target_product_bridge_20261231`
  - `2` `target_source_moments_20270102`
  - `1` `overlap_step16_lean_20261230`
- **100 `project/` modules** — assembled from `#1639`
  (`42f7a7c53f36b457914ee117de7a1a465633b998`) and upstream
  `OpenAI-chiral-20261115` (`986dd35e0c0c930b90b0cd5886fb066ff7126be0`),
  matching `n1/research/target_source_moments_20270102/upstream.tsv`
  **100/100**.

## Reproduce

From a clone containing `3bb2a6dbb24a135afebacba0242efada119c80d9` and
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
pkg="$repo/n1/research/target_many_comparison_20270102"
scratch="$(mktemp -d)"

# 1. Assemble project/ from #1639 + upstream chiral repo
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project

# 2. Extract the 1,146 research/ modules from 3bb2a6dbb into research185/
mkdir -p c3bb research185
git -C "$repo" archive 3bb2a6dbb24a135afebacba0242efada119c80d9 n1/research | tar -xf - -C c3bb
PKG="$pkg" python3 -IB -W error - <<'PY'
import os, shutil
from pathlib import Path

pkg = Path(os.environ["PKG"])
c3bb = Path("c3bb")
out = Path("research185")
for line in (pkg / "upstream.tsv").read_text().splitlines():
    _, _, upath, origin = line.split("\t")
    if not upath.startswith("research/"):
        continue
    _, git_path = origin.split(":", 1)
    dst = out / upath.split("/", 1)[1]
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(c3bb / git_path, dst)
PY

# 3. Verify sources and build (stock, local replay)
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research185
python3 -IB -W error "$pkg/verify.py" --project project --research research185 \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact185
```

For the explicit-entry build with full transitive `--fresh` kernel
replay in a single run, pass
`--out proof185 --explicit-entries --fresh`.

## Verified receipts

Local manifest pins (`shasum -a 256 -c SHA256SUMS` PASS):

| File | SHA256 |
| --- | --- |
| `SHA256SUMS` (`MANIFEST`) | `a0749e672744b157e5c720bc6b23b9dd60d770852f3a0a63ef850823867b0553` |
| `TargetManyComparison/ManyFromChessboard.lean` | `c714217b75e26d19dde00ea87854ce582afa2dae008fb26f64feae9ec38510b4` |
| `TargetManyComparison/WordComparisonFromBlocks.lean` | `41322701da311badfc1e99cdcc568996213d937c2084293a97358acc58efd6fe` |
| `TargetManyComparison/ProbesFromDefects.lean` | `89fd2ae0a60ec75418c37fff82ea309e2b7e1409b8e3e6ed72c28c364e557b99` |
| `Check.lean` | `07fb7bf527b31e2ce4e027086bd284257bd58ea9011719e0500839455ad32d9b` |
| `declarations.tsv` | `4b15bacdf5e829688bdc9171c8abdc4dfe9c1d1931cf1e70e6194ccb3d529ba5` |
| `upstream.tsv` | `df11fe53fe7c51b505b5efa83bbccfeffeeb3deae30be97614a8b435743aeb35` |
| `verify.py` | `4be0a1c433490414ea8dbeb882453b58c835f936ce1b8c2b28ba93612059e1bf` |
| `MANY_COMP_SUMMARY.md` | `bc0706688e2962b55c7a029ecd093afbf506942a301c8a613945c160ca1d57c4` |

Remote verification on `pro5kvrdma4` (Lean 4.32.0
`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, `lean -j1 --trust=0`,
`-DautoImplicit=false` on `Paper.*`/`YM.*`, `-DwarningAsError=true` on
all 4 local modules, `0`-byte warning logs on all 3
`TargetManyComparison` modules, comment-stripped forbidden-token scan
`0` hits across all 4 `.lean` files, **10** exact-type `example`
checks, **34/34** axiom queries strictly within
`[propext, Classical.choice, Quot.sound]`):

- **Stock build (`exact185`):** passed in `6:51.71` wall clock
  (`--jobs 160`, exit `0`, max RSS `7204836` KiB, local replay
  `TargetManyComparison` + `Check` PASS; `exact185/SHA256SUMS` SHA256
  `b4080dbfefae878871a43d88955fa523c58b9b24369d83638d8c0ea3936c5ba9`,
  `3753` entries).
  Unmodified upstream `Paper.TargetTests` (source SHA256
  `d689d1cc61489a05737be90880169860b60d92898ed5670b51a2a04a3ac0910a`)
  emitted `108` recoverable simplifier diagnostics
  (`Lean.Expr.appArg!` / `appFn!`) and passed
  `leanchecker -v Paper.TargetTests`.
- **Standalone `--fresh` kernel replay (`kernel-exact185`):**
  `leanchecker -v --fresh Check` passed in `25:04.10` wall clock
  (exit `0`, max RSS `8911792` KiB, `replaying Check with --fresh`;
  `RECEIPT` SHA256
  `03402cf3d62a866e1acc8320a42d0a19f8af6b509368d8c2d8eff53035067af6`).
- **Explicit-entry build + `--fresh` kernel replay (`proof185 --explicit-entries --fresh`):**
  passed in `29:38.99` wall clock (`--jobs 160`, exit `0`, max RSS
  `8912096` KiB, `0` panic diagnostics on `Paper.TargetTests` with
  explicit-entry source SHA256
  `0416f2d1e63959f1ba9b2e807162cb2ac1aef8f6a124fb8b5a1e28706d6ae712`
  confined to the scratch build tree, 4 benign upstream linter warnings,
  `replaying Check with --fresh`; `proof185/SHA256SUMS` SHA256
  `a1097d1576448303684f9b714036b404727f0e7f985d4431e4ce880f5cb87b06`,
  `3752` entries).
- **Joint pipeline wall clock:** `1920s` (`32:00`,
  `2027-01-02T16:33:12+08:00` to `2027-01-02T17:05:12+08:00`,
  `JOINT185 PASS: matched 4 local oleans, 1249/1250 closure oleans, wall=1920s`).
- **Byte-identical `.olean` objects across `exact185` and `proof185`:**
  - **4/4** local `.olean`s:
    - `TargetManyComparison/ManyFromChessboard.olean`:
      `9b8e9b0cf0b0424a3dba6c7e6254f8bb4a88c0856bbf6c3565746feafb6b8fe4`
    - `TargetManyComparison/WordComparisonFromBlocks.olean`:
      `103c40966aa9444b4725cc770b20ec834c9e04e349f0ffd3df5e657191420a92`
    - `TargetManyComparison/ProbesFromDefects.olean`:
      `6e37a386fae4c6b4565f0f938c1389c2317cc103ec25c53e0d4c6a3dda13bca1`
    - `Check.olean`:
      `7b8eb9c552011861ac75fa832322d9158b315dd36cfb7ae95e9f0922fda11242`
  - **1,249/1,250** closure `.olean`s; sole difference is
    `Paper/TargetTests.olean` (stock
    `a5c81bbe9394614fe3eaca5c0203037efce2164a9fef85f2a8fcb02cb64a6307`
    vs explicit-entry
    `ec4d0857f8eaa5aca4867650d2f88b488a5e63ba8845aceaf59862b3bb886851`).
