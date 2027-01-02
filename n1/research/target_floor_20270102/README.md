# Row 5 in Lean 4.32: non-circular closed reductions for `Schedules.Estimates.floor`

Adjoint overlap, N = 1 SU(2). Relates to
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639),
[#2872](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2872),
and
[#2879](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2879).
Guo Shaoyang (`guoshaoyang-pku`) is the human operator.

This self-contained Lean 4.32.0 package proves **five** conditional,
non-circular reduction routes into the exact **Row 5** field
(`TargetReconstruction.Energy.Schedules.Estimates.floor`) of the
`#1639` 24-row public table (`8244140586`), defined at
`TargetReconstruction/Statements/EnergyFamily.lean` line 149:

```lean
∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
  Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re
```

It duplicates **zero** upstream files: all **86** `research/` modules
are already on `main` at `3bb2a6dbb24a135afebacba0242efada119c80d9`
(and remain **86/86** blob-identical on fresh `origin/main`
`102299a46c5f9229da0bd727ad5167659c4b3aea`), and all **90** `project/`
modules (`63` `YM.*` + `27` `Paper.*`) are pinned from `#1639`
(`42f7a7c53f36b457914ee117de7a1a465633b998`) + `OpenAI-chiral-20261115`
(`986dd35e0c0c930b90b0cd5886fb066ff7126be0`).

Verified from source in a **178-module** closure (`2` local + `86`
`research/` + `90` `project/`; **`Paper.TargetTests` is NOT in the
closure**) on `pro5kvrdma5` with Lean 4.32.0
(`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, `lean -j1 --trust=0`,
`LEAN_ABORT_ON_PANIC=1`, `-DautoImplicit=false` on `Paper.*`/`YM.*`,
`-DwarningAsError=true` on both local modules, `0`-byte warning log on
`TargetFloor.FloorFromAuxAndHaar`, zero errors, zero panics).

## Contents

### 1. [`TargetFloor/FloorFromAuxAndHaar.lean`](TargetFloor/FloorFromAuxAndHaar.lean)

36 exported declarations (helpers + 5 closed routes) targeting
`TargetFloor.FloorGoal P`, which matches `Schedules.Estimates.floor`
definitionally:

- **Helpers:** `FloorGoal`, `volume_one`, `k_pos`, `volume_step`
  (`81 * V i ≤ V (i + P.k)`), `fp_re_eq`, `fp_re_nonneg`, and
  `exp_neg_succ_le_half` (using `2 ≤ exp 1 ≤ exp V` for `V ≥ 1`, valid
  for all `A₀ : ℝ`).

- **Route 1 — Auxiliary twist comparison (`AuxiliaryTwist.lean`):**
  Upstream `TwistCompared P aux` is *pointwise* in `δ ∈ Icc P.lo P.hi`,
  whereas `floor` permits `y` to depend on `(l, i, N)`. Both exact
  statements are separated cleanly:
  - `UniformTwistP` and `twistComparedP_of_uniform`: explicitly named
    uniform-in-`y` `P`-half comparison implying the second conjunct of
    `TwistCompared`.
  - `floor_of_twistCompared_and_auxLower_finset`: uses **exact**
    upstream `TwistCompared P aux` plus a finite coupling grid
    `S ⊆ Icc P.lo P.hi` (depending on `(l, i)`, independent of `N`),
    returning constant `A₀ + 1`.
  - `floor_of_twistCompared_and_auxLower_fixed`: fixed-per-`(l, i)`
    coupling corollary using **exact** upstream `TwistCompared P aux`,
    returning constant `A₀ + 1`.
  - `floor_of_uniformTwist_and_auxLower`: moving-`y(l, i, N)` version
    from `UniformTwistP P aux` plus a moving-`y` lower bound on
    `exp (-aux.scalar) * auxiliaryP`, returning constant `A₀ + 1`.
  - Note: `AuxiliaryTwist` (`|auxiliaryP| ≤ auxiliaryA`) is an *upper*
    bound used for `twist` and is not required for the lower bound
    `floor`.

- **Route 2 — Cumulant / free-energy lower bound + `#2879` `anchor` / `strict`:**
  - `fp_ge_exp_iff_log_ge`: exact log equivalence at every `(l, i, N, y)`
    using `TargetMagneticSupport.strict` (`0 < partitionP N c β` for
    every finite `N`, cutoff `c`, and real `β`).
  - `twistedIntegral_div_massIntegral_eq`: proves
    `twistedIntegral N β c / massIntegral N = (partitionP N c β : ℂ)`
    (purely real via `flux` and `mass_ne`).
  - `floor_of_cumulant_freeEnergy` and
    `floor_of_cumulant_freeEnergy_iff`: exact equivalence between
    `FloorGoal P` and a uniform-in-`N` lower bound
    `-(A * V) ≤ Real.log (partitionP ...) - P.u ...`.
  - `floor_of_raw_freeEnergy`: equivalent form written explicitly with
    `(twistedIntegral / massIntegral).re`.
  - `floor_of_origin_freeEnergy`: direct corollary of `#2879`
    `TargetMagneticSupport.anchor`, lowering to a bound on
    `log (partitionP ... 0) + β * middle (n * 2) - |β| * width (n * 2) - u`.

- **Route 3 — Uniform Haar neighborhood volume lower bound (`Twisted.Nonneg` + `#2879`):**
  - `partitionP_eq_integral_amplitude`: exact `Paper.Target` /
    `gaugeMeasure (N * 2)` integral formula for `partitionP N c β`.
  - `partitionP_integrand_eq_of_factor`: proves any pointwise real
    factor `r` from `Twisted.Nonneg` equals
    `fun U => Real.exp (β * action true U) * amplitude true c U`
    pointwise (hence automatically nonnegative and integrable).
  - `partitionP_ge_of_haar_set` and `partitionP_ge_of_nonneg_factor`:
    fixed-`N` quantitative bound `exp (-(a + b)) ≤ partitionP N c β`
    from a measurable `S ⊆ GaugeField (N * 2)` with
    `gaugeMeasure (N * 2) S ≥ ENNReal.ofReal (exp (-a))` and pointwise
    integrand bound `≥ exp (-b)`.
  - `floor_of_haar_neighborhood`,
    `floor_of_haar_neighborhood_of_factor`, and
    `floor_of_haar_neighborhood_parts`: uniform-in-`N` reductions to
    `FloorGoal P` with constant `c₁ + c₂ + c₃` (and split `action`,
    `fixed`, and `ratio` bounds).
  - `fine_link_card`, `haar_cylinder_ge`, and `floor_of_haar_cylinder`:
    product-cylinder Haar lower bound over `Set.univ.pi T`, exposing
    the exact fine-lattice link count `4 * (2N)^4` and the open scaling
    condition `α * 4 * (2N)^4 ≤ c₁ * V`.

- **Route 4 — Bridges to `#2879` `floor_of_prices` and `small` / `scalar`:**
  - `floor_of_prices_bridge`: direct wrapper around
    `TargetMagneticSupport.floor_of_prices`.
  - `floor_of_small_and_scalar`: family generalization for any
    `P : Schedules` (including growing ratios, requiring neither
    `coupling` nor `twist`) from `size`, `rate`, `shift`, `small`, and
    `scalar` via `TargetReconstruction.Energy.Slope.three_lines` and
    IVT (`LipschitzOnWith.continuousOn` from the real `rate` upper
    bound `D`).
  - `floor_of_partitions_estimates`: specialization of
    `floor_of_small_and_scalar` to the single-schedule
    `TargetReconstruction.Energy.Partitions.Estimates` (using
    `coupling` only to obtain the real Lipschitz upper bound `D`).

- **Route 5 — Exactness / sharpness under `(l, i, N)`-dependent coupling choice:**
  - `floor_of_choice_function`: accepts any choice function
    `y : ℕ → ℕ → ℕ → ℝ` depending freely on `(l, i, N)`.
  - `floor_of_sup_lower` and `floor_iff_sup_lower`: exact equivalence
    (same constant `A`) between `FloorGoal P` and a lower bound on
    `sSup ((fun y => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi)`
    under continuity on `Icc P.lo P.hi`.
  - `floor_of_sup_lower_eps`: margin variant (constant `A + 1`)
    requiring neither continuity nor boundedness above.
  - `floor_of_size_sup_lower`: derives continuity on `Icc P.lo P.hi`
    directly from the holomorphicity clause of
    `Schedules.Estimates.size`.

### 2. Supporting files

- [`Check.lean`](Check.lean): **7** exact-type `example` checks (2
  definitional match checks against `Schedules.Estimates.floor` plus 5
  direct `{ E with floor := ... }` record-update checks covering Routes
  1–5), plus the **40** `#print axioms` queries injected from
  `declarations.tsv` by `verify.py`.
- [`declarations.tsv`](declarations.tsv): **40** audited declarations
  (`36` in `TargetFloor.FloorFromAuxAndHaar` plus `4` invoked upstream
  theorems: `TargetMagneticSupport.anchor`,
  `TargetMagneticSupport.floor_of_prices`,
  `TargetMagneticSupport.strict`, and
  `TargetReconstruction.partitionP_nonneg`).
- [`upstream.tsv`](upstream.tsv): pins all **176** upstream modules
  (`86` `research/` + `90` `project/`).
- [`verify.py`](verify.py): self-contained source-integrity, closure,
  compilation, axiom, and `leanchecker` verifier.
- [`SHA256SUMS`](SHA256SUMS): local file manifest verified by
  `verify.py` (`MANIFEST` SHA256
  `c3584f3b5f37413c4fe6bd7c554f834506c062cd12947940df4528484e47ee2c`).
- [`FLOOR_SUMMARY.md`](FLOOR_SUMMARY.md): archived wave-186 summary
  note covering the initial `Check186.lean` verification pass (retained
  verbatim; packaged receipts for `Check.lean` are recorded below).

## Scope boundaries (non-circular; what remains open)

`Schedules.Estimates.floor` itself is **NOT** proved unconditionally
here. No theorem assumes `SelectionFamily`, `SelectionReal`,
`SelectionFloor`, `SuperYangMills`, or zero vacuum energy density.
Comment-stripped forbidden-token scan across both local `.lean` files
(`TargetFloor/FloorFromAuxAndHaar.lean` and `Check.lean`) finds **0**
hits (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`,
`native_decide`, `implemented_by`, `extern`, `sorryAx`, `lcProof`,
`trustCompiler`). This directory claims no mass gap, unconditional
`Paper.SuperYangMills`, ledger change (`n1/milestones/ledger.json`), or
acceptance credit.

Every open physical or analytic estimate stays an explicit named
hypothesis:

1. **Route 1 open inputs:** `TwistCompared P aux` (or `UniformTwistP P aux`
   for moving `y(l, i, N)`), plus a uniform-in-`N` lower bound
   `exp (-(A₀ * V)) ≤ exp (-aux.scalar) * auxiliaryP` (on a finite
   `(l, i)`-grid for pointwise `TwistCompared`, or at moving `y(l, i, N)`
   for `UniformTwistP`).
2. **Route 2 open input:** a uniform-in-`N` lower bound
   `-(A * V) ≤ Real.log (partitionP ...) - u` (or the `β = 0` anchor
   bound `log (partitionP ... 0) + β * middle - |β| * width - u ≥ -(A * V)`).
   `#2879` `strict` guarantees finiteness at each fixed `N`, not
   uniformity in `N`.
3. **Route 3 open input:** a uniform-in-`N` measurable set
   `S ⊆ GaugeField (n * 2)` of Haar measure `≥ exp (-(c₁ * V))` on which
   the real nonnegative `partitionP` integrand is `≥ exp (-(c₂ * V))`
   (with `u ≤ c₃ * V`). For a product cylinder `Set.univ.pi T`, the
   fine-lattice link count is `4 * (2N)^4`, so the scaling condition
   `α * 4 * (2N)^4 ≤ c₁ * V` remains open (`#2879` supplies no
   cutoff-independent Haar measure estimate of its witness
   neighborhood).
4. **Route 4 open inputs:** for `floor_of_prices_bridge`, a lower bound
   on `(P.F ...).re`, a `cost` upper bound at `x`, and control of the
   fine-plaquette error
   `|(P.b ...).re - x| * (2 * width (n * 2)) ≤ d * V`. For
   `floor_of_small_and_scalar`, the original `size`, `rate`, `shift`,
   `small`, and `scalar` estimates (all `l`).
5. **Route 5 open input:** a uniform-in-`N` lower bound on
   `sSup ((fun y => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi)` (plus
   continuity on `Icc P.lo P.hi` for the exact-constant equivalence).

## Upstream provenance (`upstream.tsv`)

All **176** upstream entries are pinned without duplicating upstream
source files:

- **86 `research/` modules** — **23** in
  `n1/research/target_magnetic_support_20270101/`, **44** in
  `n1/research/target_reconstruction_20261230/`, and **19** in
  `n1/research/target_vacuum_continuation_20270101/`. Verified **86/86**
  exact SHA256 matches against
  `3bb2a6dbb24a135afebacba0242efada119c80d9` via `git cat-file --batch`
  and **86/86** blob-identical on fresh `origin/main`
  (`102299a46c5f9229da0bd727ad5167659c4b3aea`).
- **90 `project/` modules** (`63` `YM.*` + `27` `Paper.*`) — verified
  **90/90** against `pro5kvrdma5`'s `project/` tree during `exact186`
  and `proof186` (`verify.py` enforces exact SHA256 equality on every
  entry), and matching `target_energy_sign_20270102/upstream.tsv`
  **90/90** with zero mismatches. **`Paper.TargetTests` is NOT in the
  closure.**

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
pkg="$repo/n1/research/target_floor_20270102"
scratch="$(mktemp -d)"

# 1. Assemble project/ from #1639 + upstream chiral repo
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project

# 2. Extract the 86 research/ modules from 3bb2a6dbb into research186/
mkdir -p research186
git -C "$repo" archive 3bb2a6dbb24a135afebacba0242efada119c80d9 \
  n1/research/target_magnetic_support_20270101 \
  n1/research/target_reconstruction_20261230 \
  n1/research/target_vacuum_continuation_20270101 | tar -xf - -C research186

# 3. Verify sources and build (stock, local replay)
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research186
python3 -IB -W error "$pkg/verify.py" --project project --research research186 \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out exact186

# 4. Full transitive --fresh kernel replay build
python3 -IB -W error "$pkg/verify.py" --project project --research research186 \
  --mathlib "$MATH" --lean "$LEAN" --jobs 160 --out proof186 --fresh
```

## Verified receipts

Local manifest pins (`shasum -a 256 -c SHA256SUMS` PASS):

| File | SHA256 |
| --- | --- |
| `SHA256SUMS` (`MANIFEST`) | `c3584f3b5f37413c4fe6bd7c554f834506c062cd12947940df4528484e47ee2c` |
| `TargetFloor/FloorFromAuxAndHaar.lean` | `f78fdb5e438c29d419dbd9cd8e595de9380dfbd1fd4c46e92299be1dc5bb6e75` |
| `Check.lean` | `7cd46a7a5f4dcbd6ea418ab2dc71dbacbd01974366132781b2924b0f78985767` |
| `declarations.tsv` | `aec407c33a05926edde50be7182a6a731fbcd38ec49196255f752c4e5408ae2f` |
| `upstream.tsv` | `8abf260da3cb52ee2a477fd1316bef3d04fbd388a374fb56531592d4eee04fc1` |
| `verify.py` | `549d3ee9ff6c03b8668a92181b1534a0f20f67e029c68eba1386940d750abeed` |
| `FLOOR_SUMMARY.md` | `5eeece6b5c717863f0cb1fe83fea4d6553e115e78deec3e37e6d46f4421eb02a` |

Remote verification on `pro5kvrdma5` (Lean 4.32.0
`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, `lean -j1 --trust=0`,
`LEAN_ABORT_ON_PANIC=1`, `-DautoImplicit=false` on `Paper.*`/`YM.*`,
`-DwarningAsError=true` on both local modules, `0`-byte warning log on
`TargetFloor.FloorFromAuxAndHaar`, `Paper.TargetTests` absent from
closure, **7** exact-type `example` checks, **40/40** axiom queries
strictly within `{propext, Classical.choice, Quot.sound}`):

- **Stock build (`exact186`):** passed in `4:59.21` wall clock
  (`--jobs 160`, exit `0`, max RSS `6903172` KiB, local replay
  `TargetFloor.FloorFromAuxAndHaar` + `Check` PASS;
  `exact186/SHA256SUMS` SHA256
  `c6901ee6cc49402184f2f39a9508910654bb09c1e69cfe35136bbc4f9af4195f`).
- **Standalone `--fresh` kernel replay (`kernel-exact186`):**
  `leanchecker -v --fresh Check` passed in `19:59.97` wall clock
  (exit `0`, max RSS `8386960` KiB, `replaying Check with --fresh`;
  `RECEIPT` SHA256
  `4a830d2511d4f460798ebf015655f04757eae7e6237ae194ce3e961386db2c2c`).
- **Fresh-replay build (`proof186 --fresh`):** passed in `25:04.63`
  wall clock (`--jobs 160`, exit `0`, max RSS `8386820` KiB,
  `replaying Check with --fresh`; `proof186/SHA256SUMS` SHA256
  `67013c4d2672c10e209dafcef5439ad5504cf9debec12a7409ac925e01e34a71`).
- **Joint pipeline wall clock:** `1505s` (`25m05s`,
  `2027-01-02T16:36:11+08:00` to `2027-01-02T17:01:16+08:00`,
  `JOINT186 PASS: matched 2 local oleans (and all 178 closure oleans byte-for-byte) in 1505s`).
- **Byte-identical `.olean` objects across `exact186` and `proof186`:**
  - **178/178** closure `.olean`s (`closure-diff186` = `0` bytes).
  - **2/2** local `.olean`s:
    - `TargetFloor/FloorFromAuxAndHaar.olean`:
      `6d7dc2e3bcd7ed968d7f4d2f83f798be9dfc0552bf45a92dd889640404ce9051`
    - `Check.olean`:
      `d110348f47dc587a5cd7764129787f44db5a39a7f9f6a0f0cd544a500c83359a`
