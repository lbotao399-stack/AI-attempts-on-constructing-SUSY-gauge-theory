# Wave 186 — Closed Reductions for Row 5 (`Schedules.Estimates.floor`)

## Target and Baseline

- **Row:** Row 5 (`Schedules.Estimates.floor`) of the `#1639` 24-row public table (`8244140586`)
- **`origin/main` SHA:** `3bb2a6dbb24a135afebacba0242efada119c80d9`
- **Exact target statement** (`TargetReconstruction/Statements/EnergyFamily.lean`, line 149):
  ```lean
  ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc P.lo P.hi,
    Real.exp (-(A * P.family.V (i * P.k))) ≤ (P.FP l (i * P.k) N y).re
  ```
- **Node:** `pro5kvrdma5` (`VM-16-8-ubuntu`, 384 vCPU, load `10.66`, `1.1 TiB` RAM available at probe time)
- **Remote directory:** `/data/guoshaoyang/susy-lean-verify-xu21-20261228-0151/target150/work186_floor/`
- **Local directory:** `/Users/guoshaoyang/Desktop/workdir/Ideas/susy-dot-verifications/remote-runs/astra-side-1229-2203/priority/target150/src186/`

## Verification Summary

| Metric | Result |
|---|---|
| Lean version | `4.32.0` (`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Release) |
| External `project/` source hash check (`upstream.tsv`) | `checked=95 bad=0` |
| Mathlib `lake-manifest.json` SHA-256 | `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd` |
| Transitive closure | `total=178` (`local=2`, `research=86`, `project=90`) |
| `Paper.TargetTests` present | `False` |
| Forbidden tokens in local modules (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`) | `0` |
| Local build flags | `--jobs 160 --trust=0 -DwarningAsError=true` (`LEAN_ABORT_ON_PANIC=1`, `LEAN_NUM_THREADS=1`, `CUDA_VISIBLE_DEVICES=""`, `nice -n 10`) |
| From-scratch build (`178/178` modules) | `308.55s` (`rc=0`, `OLEAN_COUNT: 178`) |
| `#print axioms` (`Check186`) | `checked=40 expected=40 missing=0 NON_STANDARD=0` (strictly `{propext, Classical.choice, Quot.sound}`) |
| `leanchecker -v --fresh Check186` | `rc=0`, wall `1188.65s` (`19:48.64`), peak RSS `8387708 KB` (~`8.00 GiB`) |
| Total pipeline wall time (`build186_clean.time`) | `24:57.58`, exit status `0` |

## What Is Proved (Closed, Non-Circular Reductions)

All theorems reside in `TargetFloor/FloorFromAuxAndHaar.lean` and are type-checked directly against the real upstream `Schedules.Estimates.floor` field in `Check186.lean`.

### Helpers
- `TargetFloor.FloorGoal` — exact `abbrev` matching `Schedules.Estimates.floor`.
- `volume_one`, `k_pos`, `volume_step`, `fp_re_eq`, `fp_re_nonneg`, `exp_neg_succ_le_half` (using `2 ≤ exp 1 ≤ exp V` for `V ≥ 1`, valid for all `A₀ : ℝ`).

### Route 1 — Auxiliary Twist Comparison (`AuxiliaryTwist.lean`)
- **Important quantifier distinction:** Upstream `TwistCompared P aux` is *pointwise* in `δ ∈ Icc P.lo P.hi`, whereas `floor` permits `y` to depend on `(l, i, N)`.
- `UniformTwistP` & `twistComparedP_of_uniform` — explicitly named uniform-in-`y` `P`-half comparison; implies the second conjunct of `TwistCompared`.
- `floor_of_twistCompared_and_auxLower_finset` — uses **exact** upstream `TwistCompared P aux` plus a finite coupling grid `S ⊆ Icc P.lo P.hi` (depending on `(l, i)`, independent of `N`), returning constant `A₀ + 1`.
- `floor_of_twistCompared_and_auxLower_fixed` — fixed-per-`(l, i)` coupling corollary using **exact** upstream `TwistCompared P aux`, returning constant `A₀ + 1`.
- `floor_of_uniformTwist_and_auxLower` — moving `y(l, i, N)` version from `UniformTwistP P aux` plus a moving-`y` lower bound on `exp (-aux.scalar) * auxiliaryP`, returning constant `A₀ + 1`.
- Note: `AuxiliaryTwist` (`|auxiliaryP| ≤ auxiliaryA`) is an *upper* bound used for `twist` and is not needed for the lower bound `floor`.

### Route 2 — Cumulant / Free-Energy Lower Bound + `TargetMagneticSupport.strict`
- `fp_ge_exp_iff_log_ge` — exact log equivalence at every `(l, i, N, y)` using `TargetMagneticSupport.strict` (`0 < partitionP N c β` for all finite `N`, cutoff `c`, real `β`).
- `twistedIntegral_div_massIntegral_eq` — confirms `twistedIntegral N β c / massIntegral N = (partitionP N c β : ℂ)` (zero imaginary part, via `flux` and `mass_ne`).
- `floor_of_cumulant_freeEnergy` & `floor_of_cumulant_freeEnergy_iff` — exact equivalence between `FloorGoal P` and a uniform-in-`N` lower bound `-(A * V) ≤ Real.log (partitionP ...) - P.u ...`.
- `floor_of_raw_freeEnergy` — same statement written explicitly with `(twistedIntegral / massIntegral).re`.
- `floor_of_origin_freeEnergy` — direct corollary of `#2879` `TargetMagneticSupport.anchor` (from a lower bound on `log (partitionP ... 0) + β * middle (n * 2) - |β| * width (n * 2) - u`).

### Route 3 — Uniform Haar Neighborhood Volume Lower Bound (`#2879` + `Twisted.Nonneg`)
- `partitionP_eq_integral_amplitude` — exact `Paper.Target` / `gaugeMeasure (N * 2)` formula for `partitionP N c β`.
- `partitionP_integrand_eq_of_factor` — proves any pointwise real factor `r` from `Twisted.Nonneg` equals `fun U => Real.exp (β * action true U) * amplitude true c U` pointwise (hence automatically nonnegative and integrable).
- `partitionP_ge_of_haar_set` & `partitionP_ge_of_nonneg_factor` — fixed-`N` quantitative lower bound `exp (-(a + b)) ≤ partitionP N c β` from a measurable `S ⊆ GaugeField (N * 2)` with `gaugeMeasure (N * 2) S ≥ ENNReal.ofReal (exp (-a))` and pointwise integrand bound `≥ exp (-b)`.
- `floor_of_haar_neighborhood`, `floor_of_haar_neighborhood_of_factor`, `floor_of_haar_neighborhood_parts` — uniform-in-`N` reductions to `FloorGoal P` with constant `c₁ + c₂ + c₃` (and split `action` / `fixed` / `ratio` bounds).
- `fine_link_card`, `haar_cylinder_ge`, `floor_of_haar_cylinder` — product-cylinder Haar lower bound over `Set.univ.pi T`, exposing the exact fine-lattice link count `4 * (2N)^4` and the open scaling condition `α * 4 * (2N)^4 ≤ c₁ * V`.

### Route 4 — Bridges to `#2879` `floor_of_prices` and `small` / `scalar`
- `floor_of_prices_bridge` — direct bridge to `TargetMagneticSupport.floor_of_prices`.
- `floor_of_small_and_scalar` — family generalization for any `P : Schedules` (including growing ratios, no `coupling` or `twist` required) from `size`, `rate`, `shift`, `small`, and `scalar` via `TargetReconstruction.Energy.Slope.three_lines` and IVT (`LipschitzOnWith.continuousOn` from the real `rate` upper bound `D`).
- `floor_of_partitions_estimates` — specialization of `floor_of_small_and_scalar` to the single-schedule `TargetReconstruction.Energy.Partitions.Estimates` (using `coupling` only to derive the real Lipschitz upper bound `D`).

### Route 5 — Exactness / Sharpness under `(l, i, N)`-Dependent Coupling Choice
- `floor_of_choice_function` — accepts any choice function `y : ℕ → ℕ → ℕ → ℝ` depending freely on `(l, i, N)`.
- `floor_of_sup_lower` & `floor_iff_sup_lower` — exact equivalence (same constant `A`) between `FloorGoal P` and a lower bound on `sSup ((fun y => (P.FP l (i * P.k) N y).re) '' Icc P.lo P.hi)` under continuity on `Icc P.lo P.hi`.
- `floor_of_sup_lower_eps` — margin variant (constant `A + 1`) requiring neither continuity nor boundedness above.
- `floor_of_size_sup_lower` — derives continuity directly from the holomorphicity clause of `Schedules.Estimates.size`.

## What Remains Open (NOT Proved Here)

`Schedules.Estimates.floor` itself is **not** closed unconditionally. Every physical/analytic estimate stays an explicit named hypothesis:

1. **Route 1 open inputs:** `TwistCompared P aux` (or `UniformTwistP P aux` for moving `y(N)`), plus a uniform-in-`N` exponential lower bound `exp (-(A₀ * V)) ≤ exp (-aux.scalar) * auxiliaryP` (on a finite `(l, i)`-grid for pointwise `TwistCompared`, or at moving `y(l, i, N)` for `UniformTwistP`).
2. **Route 2 open input:** a uniform-in-`N` lower bound `-(A * V) ≤ log (partitionP ...) - u` (or the `β = 0` anchor bound `log (partitionP ... 0) + β * middle - |β| * width - u ≥ -(A * V)`). `#2879` `strict` proves finiteness at each fixed `N`, not uniformity in `N`.
3. **Route 3 open input:** a uniform-in-`N` measurable set `S ⊆ GaugeField (n * 2)` of Haar measure `≥ exp (-(c₁ * V))` on which the real nonnegative `partitionP` integrand is `≥ exp (-(c₂ * V))` (with `u ≤ c₃ * V`). For a product cylinder `Set.univ.pi T`, the link count is `4 * (2N)^4`, so the scaling `α * 4 * (2N)^4 ≤ c₁ * V` is open (and `#2879` gives no cutoff-independent measure estimate of its witness neighborhood).
4. **Route 4 open inputs:** for `floor_of_prices_bridge`, a lower bound on `(P.F ...).re`, a `cost` upper bound at `x`, and controlling the fine-plaquette error `|(P.b ...).re - x| * (2 * width (n * 2)) ≤ d * V`. For `floor_of_small_and_scalar`, the original `size`, `rate`, `shift`, `small`, and `scalar` estimates (all `l`).
5. **No circularity:** no theorem assumes `SelectionFamily`, `SelectionReal`, `SelectionFloor`, `SuperYangMills`, or zero vacuum energy density.
