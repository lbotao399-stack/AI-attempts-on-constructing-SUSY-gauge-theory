# Step 30(a) in Lean 4.32: non-circular reductions for `sign`, `energy`, and `vacuum`

Adjoint overlap, N = 1 SU(2). Relates to
[#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
and
[#2872](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2872).
Guo Shaoyang (`guoshaoyang-pku`) is the human operator.

This self-contained Lean 4.32.0 package gives non-circular reductions for
Step 30(a) across three exact target clauses from `TargetReconstruction`:

- **Row 7 (`TargetReconstruction.Energy.Schedules.Estimates.sign`)**
- **Row 13 (`TargetReconstruction.OneArray.energy`)**
- **Row 22 (`TargetReconstruction.UpperFluxLaws.vacuum`)**

It duplicates **zero** upstream files: all **46** `research/` modules
(`n1/research/target_reconstruction_20261230/`) are already on `main` at
`143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` (and remain **46/46**
blob-identical on `c3e5666a8390d682eeb4b794a37035e148828e1b`), and all
**90** `project/` modules (`63` `YM.*` + `27` `Paper.*`) are pinned from
`#1639` (`42f7a7c53f36b457914ee117de7a1a465633b998`) +
`OpenAI-chiral-20261115` (`986dd35e0c0c930b90b0cd5886fb066ff7126be0`).

Verified from source in a **139-module** closure (`3` local + `46`
`research/` + `90` `project/`; **`Paper.TargetTests` is NOT in the
closure**) on `pro5kvrdma5` with Lean 4.32.0
(`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, `lean -j1 --trust=0`,
`LEAN_ABORT_ON_PANIC=1`, `-DwarningAsError=true` on all 3 local modules,
zero warnings, zero errors, zero panics).

## Contents

### 1. [`TargetEnergySign/SignFromTwistEnergy.lean`](TargetEnergySign/SignFromTwistEnergy.lean)
19 exported theorems for **Row 7 (`Schedules.Estimates.sign`, isolated as `SignClause P`)**:

- **Volume growth:** `volume_tendsto_atTop`, `volume_one_le`,
  `volume_pos`, `volume_step` (`81 * V i ≤ V (i + P.k)`).
- **`twist` ratio bounds:** `twist_of_auxiliary` (invokes
  `TargetReconstruction.Energy.twistFromTwo`), `ratio_le_one_add_of_twist`,
  `ratio_le_two_of_twist`.
- **One-sided secant bound for `logDeriv`:**
  `logDeriv_le_secant_of_mono_shift`,
  `logDeriv_le_secant_of_mono_logDeriv` (log-convex specialization,
  `M = 0`), `mono_shift_of_second_deriv_lower`, and the exact sharpness
  witness `logDeriv_secant_sharp` on `exp (-(M / 2) * t^2)`.
- **Reductions for `Schedules.Estimates.sign`:**
  `neg_en_le_of_ratio_bounds`, `sign_of_twist_and_secant`,
  `sign_of_uniform_right_cap` (handles the `δ → P.hi⁻` boundary via any
  uniform right-hand ratio cap `q (β + h) ≤ exp (α * V i)`),
  `sign_of_logConvex_and_cap`, and `sign_of_energy_tail`.
- **Schedule-shift energy transfer:** `en_shift_eq` and
  `neg_en_shift_contraction` (factor `1/81` contraction from
  `81 * V i ≤ V (i + P.k)` at equal bare coupling).
- **Non-vacuity sanity check:** `exp_decay_model_en_nonneg` on
  `q(t) = exp (-(κ * V) * t)` (`κ ≥ 0`, `V > 0`).

*(Note: the header doc-comment in the hash-pinned file mentions a
47-module `TargetReconstruction` closure; the exact verified closure
contains **46** `research/` modules, **90** `project/` modules, and
**3** local modules = **139** modules total.)*

### 2. [`TargetEnergySign/VacuumFromEnergy.lean`](TargetEnergySign/VacuumFromEnergy.lean)
15 exported theorems for **Row 13 (`OneArray.energy`, isolated as `OneArrayEnergyClause`)**
and **Row 22 (`UpperFluxLaws.vacuum`, via `vacuumEnergySum`)**:

- **Consequences of `Model.Seen`:** `seen_implies_FP_limit`,
  `seen_ratio_le_one_of_twist`.
- **Cantor diagonalization & energy extraction:** `diagonal_subseq_Icc`,
  `bounded_energies_of_logDeriv_bound`, `extract_energy_subseq_from_seen`
  (upgrades `Model.Seen` to `Model.At` for all `m` simultaneously along
  one `StrictMono t` without invoking `SelectionFamily`), and
  `energy_subseq_of_bounded`.
- **Sign of the limit `ℓ`:** `nonpos_limit_of_upper_small`,
  `upper_small_of_en_upper_small`, `nonneg_limit_of_sign`, and
  `zero_limit_of_sign_and_upper_small`.
- **Row 13 & Row 22 reductions:** `oneArray_energy_of_bounded_and_nonpos`,
  `flux_vacuum_nonpos_of_energy_tie`, `flux_vacuum_of_oneArray_energy`,
  `vacuum_zero_of_sign_and_tie`, and the end-to-end composition
  `step30a_from_seen_and_sign` (`Model.Seen` + `BoundedEnergies` +
  `UpperSmallEnergies` + `sign` + `LimitDataOnNonpos` + `EnergyTie` ⟶
  `Model.At`, `OneArrayEnergyClause`, `ℓ = 0`, `vacuumEnergySum ≤ 0`, and
  `vacuumEnergySum = 0`).

### 3. Supporting files
- [`Check.lean`](Check.lean): 3 exact definitional type-compatibility
  `example` checks against `Schedules.Estimates.sign`,
  `OneArray.energy`, and `UpperFluxLaws.vacuum` (plus the 34
  `#print axioms` queries injected from `declarations.tsv` by
  `verify.py`).
- [`declarations.tsv`](declarations.tsv): 34 audited theorems (`19` in
  `TargetEnergySign.SignFromTwistEnergy`, `15` in
  `TargetEnergySign.VacuumFromEnergy`).
- [`upstream.tsv`](upstream.tsv): pins all 136 upstream modules (`46`
  `research/` + `90` `project/`).
- [`verify.py`](verify.py): self-contained source-integrity, closure,
  compilation, axiom, and `leanchecker` verifier.
- [`SHA256SUMS`](SHA256SUMS): local file manifest.
- [`ENERGY_SIGN_SUMMARY.md`](ENERGY_SIGN_SUMMARY.md): archived wave-184B
  summary note covering the step-0 `dot_old_scalar` audit and the
  initial `Check184B.lean` verification pass (retained verbatim;
  packaged receipts for `Check.lean` are recorded below).

## Scope boundaries (non-circular; what remains open)

No theorem in this package invokes `Energy.SelectionFamily`, `OneInputs`,
or assumes `e = 0` for all couplings. Comment-stripped forbidden-token
scan across all 3 `.lean` files finds **0** hits (`sorry`, `admit`,
`axiom`, `unsafe`, `opaque`, `partial`, `native_decide`,
`implemented_by`, `extern`, `sorryAx`, `lcProof`, `trustCompiler`).
This directory claims no mass gap, unconditional `Paper.SuperYangMills`,
ledger change (`n1/milestones/ledger.json`), or acceptance credit.

Every open physical estimate is passed explicitly as a hypothesis (never
axiomatized):

1. `AuxiliaryTwist` — already proved in
   `TargetReconstruction.Twisted.Positive`, kept explicit here to stay
   on the minimal 46-module `research/` closure.
2. `TwistCompared` — comparison of physical and auxiliary partition
   functions (`TargetReconstruction.Energy.TwistCompared P A`).
3. `UniformRightCap` (or a right comparison coupling `δ' ∈ Icc P.lo P.hi`
   with positive `F`-floor) — **boundary caveat:** in
   `sign_of_twist_and_secant`, `δ ∈ Ioo P.lo P.hi` approaches `P.hi⁻`,
   so a uniform `h > 0` keeping `δ' ∈ Icc P.lo P.hi` does not exist
   under bounded `b`-slope; `sign_of_uniform_right_cap` covers the
   extended-interval / uniform-cap formulation honestly.
4. `LogCurvatureLower` — one-sided lower slope `-C₂ * V i` on
   `logDeriv q` (or `C₂ = 0` log-convexity).
5. `LowerTailRatio` — uniform lower bound `exp (-B) ≤ r` when `H ≤ K`.
6. `BoundedEnergies` — `|en| ≤ C` (or `|logDeriv q| ≤ C' * V`).
7. `UpperSmallEnergies` — one-sided `en ≤ ε` (triggers `ℓ ≤ 0` without
   `SelectionFamily`).
8. `LimitDataOnNonpos` — non-vacuum continuum-limit fields of
   `LimitData X W` on the `ℓ ≤ 0` branch.
9. `EnergyTie` — Vacuum energy (13) trace identity relating `e` to
   `κ * vacuumEnergySum` with `κ > 0`.

*(For the alternative direct route `sign_of_energy_tail`, the finite-volume
bound `-en ≤ ε` is likewise passed explicitly as a hypothesis.)*

## Upstream provenance (`upstream.tsv`)

All **136** upstream entries are pinned without duplicating upstream
source files:

- **46 `research/` modules** — all under
  `n1/research/target_reconstruction_20261230/`, verified **46/46**
  SHA256 matches against `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` and
  **46/46** blob-identical on fresh `origin/main`
  (`c3e5666a8390d682eeb4b794a37035e148828e1b`).
- **90 `project/` modules** (`63` `YM.*` + `27` `Paper.*`) — verified
  **90/90** against `pro5kvrdma5`'s `project/` tree during the
  `exact184b` and `proof184b` runs (`verify.py` enforces exact SHA256
  equality on every entry), matching `public183/upstream.tsv` **90/90**
  and `public174/upstream.tsv` **84/84** on all shared entries (the 6
  additional modules are `Paper.{Average,Charge,Duality,Partition,Step03,Wilson}`).
  `Paper.TargetTests` is **not** in the closure.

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
pkg="$repo/n1/research/target_energy_sign_20270102"
scratch="$(mktemp -d)"

# 1. Assemble project/ from #1639 + upstream chiral repo
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project

# 2. Extract the 46 research/ modules from 143b02dca into research184b/
mkdir -p research184b
git -C "$repo" archive 143b02dca0fe8ce575dfdce06e28e3d7daddbf3b \
  n1/research/target_reconstruction_20261230 | tar -xf - -C research184b

# 3. Verify sources and build (stock, local replay)
python3 -IB -W error "$pkg/verify.py" --sources-only --project project --research research184b
python3 -IB -W error "$pkg/verify.py" --project project --research research184b \
  --mathlib "$MATH" --lean "$LEAN" --jobs 80 --out exact184b

# 4. Full transitive --fresh kernel replay build
python3 -IB -W error "$pkg/verify.py" --project project --research research184b \
  --mathlib "$MATH" --lean "$LEAN" --jobs 80 --out proof184b --fresh
```

## Verified receipts

Local manifest pins (`shasum -a 256 -c SHA256SUMS` PASS):

| File | SHA256 |
| --- | --- |
| `SHA256SUMS` (`MANIFEST`) | `3746af3000647db1c212a75b62c326052e6852e176e8392dbb801a19fd9ec98e` |
| `TargetEnergySign/SignFromTwistEnergy.lean` | `637de3dfe37d24ec983da041b01cd12760f0f748d34171299f04561e82e869ce` |
| `TargetEnergySign/VacuumFromEnergy.lean` | `9e15e2f2f6d8d513d213904f78773afca98c2e54ad6c5bcd32c9e95a12d8a046` |
| `Check.lean` | `d2355622da5acbc3e51db53fd88a9c13c4bc4a28c3fa5db753602cedafe0b82d` |
| `declarations.tsv` | `68bd94256c97c2984358b2d27778029619b83ffd42e6a504cd46b11333b41702` |
| `upstream.tsv` | `0b9a65d0c4dbc59c514c266dad8fa5baf9c0c466dd06dc9834fe6fafea061821` |
| `verify.py` | `f32a28912710b8531f91e62e71974b632c5a346d9594df8c93da3083c004c145` |
| `ENERGY_SIGN_SUMMARY.md` | `84afcd839c23b553a3430fb9b5977dd78283c30c142203db8f56a8cd6a49fc6d` |

Remote verification on `pro5kvrdma5` (Lean 4.32.0
`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, `lean -j1 --trust=0`,
`LEAN_ABORT_ON_PANIC=1`, `-DautoImplicit=false` on `Paper.*`/`YM.*`,
`-DwarningAsError=true` on all 3 local modules, `0`-byte warning logs on
both `TargetEnergySign` modules, `Paper.TargetTests` absent from closure,
**3** exact-type `example` checks, **34/34** axiom queries strictly
within `{propext, Classical.choice, Quot.sound}`):

- **Stock build (`exact184b`):** passed in `9:05.90` wall clock
  (`--jobs 80`, exit `0`, max RSS `6848408` KiB, local replay
  `TargetEnergySign` + `Check` PASS; `exact184b/SHA256SUMS` SHA256
  `a67342f5a45fbffad510805b20d258f56af21c38b2d071f9e5bda5da5a7d0d3a`).
- **Standalone `--fresh` kernel replay (`kernel-exact184b`):**
  `leanchecker -v --fresh Check` passed in `41:01.57` wall clock
  (exit `0`, max RSS `8371348` KiB, `replaying Check with --fresh`;
  `RECEIPT` SHA256
  `9e19ceffd9b55ed02a821d09817316a46aab4338e89c339371ceebffca3726ac`).
- **Fresh-replay build (`proof184b --fresh`):** passed in `49:08.61`
  wall clock (`--jobs 80`, exit `0`, max RSS `8370976` KiB,
  `replaying Check with --fresh`; `proof184b/SHA256SUMS` SHA256
  `9e2cae89556a7b0b8932e92848e78d79f1a0e2413420f6e8378cef7303979b9c`).
- **Joint pipeline wall clock:** `3008s` (`50m08s`,
  `2027-01-02T04:57:05+08:00` to `2027-01-02T05:47:13+08:00`,
  `JOINT184B PASS: matched 3 local oleans (and all 139 closure oleans byte-for-byte) in 3008s`).
- **Byte-identical `.olean` objects across `exact184b` and `proof184b`:**
  - **139/139** closure `.olean`s (`closure-diff184b` = `0` bytes).
  - **3/3** local `.olean`s:
    - `TargetEnergySign/SignFromTwistEnergy.olean`:
      `c04fde31d5dc44f9184b5aa7efd2b2a7906693433fcd2e1c5baa58261bb02811`
    - `TargetEnergySign/VacuumFromEnergy.olean`:
      `a2869d12215be9da15e068294ea99c40651936dc89fc9e89fee99e4db746fb05`
    - `Check.olean`:
      `3a2d0d54e154c644617ec77f51582d1dd1ccdbd2f43b9a9b31660233db1dc5bc`
