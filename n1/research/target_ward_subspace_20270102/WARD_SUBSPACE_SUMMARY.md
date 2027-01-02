# Wave 182: Finite-Cutoff-to-Continuum Ward Reductions (`TargetWardSubspace`)

**Scope:** Closed, non-circular Lean 4.32.0 limit-transfer theorems for the 6 unclaimed Ward rows (Rows 16–21 of `#1639` public table `8244140586`) directly targeting the actual `TargetReconstruction` definitions on `origin/main` (`143b02dca0fe8ce575dfdce06e28e3d7daddbf3b`), restricted **strictly to words of the finite-dimensional subspace `M`** for Rows 16–20 and separated words / shrinking boxes for Row 21.

**What this does and does NOT claim:**
- Every theorem below is proved from `{propext, Classical.choice, Quot.sound}` with zero `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`partial`/`native_decide`, `--trust=0`, `-DwarningAsError=true`, and `LEAN_ABORT_ON_PANIC=1`.
- **No Ward row is claimed unconditionally closed.** Each row is reduced cleanly to explicit finite-cutoff lattice Ward, breaking, reading, or defect estimates (listed under *Open* for each row).
- Note on `BareListInputs`: that identifier does not exist on `origin/main` (`143b02dca0fe8ce575dfdce06e28e3d7daddbf3b`); `LimitData` is the target structure consumed by `BareInputs`/`OneInputs`/`OpenInputs`, and `Check182.check_limitData_assemble` verifies exact definitional assembly of `TargetReconstruction.LimitData`.
- `Paper.SmearedWard` is not on `origin/main` or in `$sx/project/`; it was compiled from source from `origin/work/ward-smeared-check-20261230:paper/ward/SmearedWard.lean` (commit `2f7ea5f5a2d2d250825c5a08d88922b54c93a543`, SHA-256 `45a324e1eae2026ad35b413db9486d43669e17bb37b82d1d3c735d76085aa9a4`).
- `Paper.TargetTests` is present in `exact177/Paper/TargetTests.{lean,olean}` (symlinked into `work182_wardsub/oleans/Paper/TargetTests.olean`), SHA-256 `d689d1cc61489a05737be90880169860b60d92898ed5670b51a2a04a3ac0910a`.

## Shared Upstream Statement Fingerprints (`origin/main` `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b`)

| File | SHA-256 |
|---|---|
| `TargetReconstruction/Statements/OpenInputs.lean` | `0a26dfcbacb24147272f0d812eece8c00a3945b974ea0efb66229e81c9981bdf` |
| `TargetReconstruction/Statements/LowerInputs.lean` | `fd6575f9806504751e129cdc8180e32c9543516254eb4b5dcc68a306e24a5450` |
| `TargetReconstruction/Statements/AverageInputs.lean` | `634e1bee1832e9e8e8d0b14dd9c79dfbebcc1acb5415523c206d510c8dabced7` |
| `TargetReconstruction/Statements/BareLabels.lean` | `08220afb743796ace69c2b69a1b8ccc02ed7150de23e7e4dd69680e8e4704eda` |
| `TargetReconstruction/Statements/MomentumFromLower.lean` | `aee75e0565c137758ad6eaa6c262fe1ae9bd65ae5dc57a5329ac01de49401ec4` |
| `TargetReconstruction/Statements/AlgebraFromLower.lean` | `dcfd6ac0e20be662725947d56d021782d8abab23fc0a6f63e929cf38f5280f49` |
| `TargetReconstruction/Statements/NullFromLower.lean` | `ae92025cb8a20f7cc9e66729d3c594ff4cf92d8559716c3c7e14a7c06916a1e8` |
| `TargetReconstruction/Statements/FluxInputs.lean` | `1c7c6b30dae222930e6a2af0bb566739145fc45f2236ed9d43beed9709171b8b` |
| `TargetReconstruction/Statements/WardInputs.lean` | `ee7a8f7f85a416cc0137f88bc49a69aec6604ba111623a73830990f350e3a094` |
| `TargetReconstruction/Statements/CurrentInputs.lean` | `4d3e8a5e6608d8418b994ddb3dfd4c26154fc12bd1d2b8b4c20fef070c43b5a8` |
| `TargetReconstruction/Statements/OneInputs.lean` | `07d90d93bc0ce009a13ecbd26f82587e2d52f579706619a40bedffb1f9e7cae2` |
| `Paper/Target.lean` (`exact177`) | `8f8d61b905d8a7671355fa6671b92d49b22a892fbf3e8b328190b4be9c08483d` |
| `Paper/TargetTests.lean` (`exact177`) | `d689d1cc61489a05737be90880169860b60d92898ed5670b51a2a04a3ac0910a` |
| `Paper/Step24.lean` (`exact177`) | `3311af98aa2832294618b6f6bd14d00e732db9aca10a525d1994f2ea1c6f8ee9` |

## Shared Infrastructure (`TargetWardSubspace/Common.lean`, 579 lines)

Exported audited theorems:
- `insertion_apply`: evaluation formula for finite-cutoff smeared insertion CLM.
- `quotientTest_spec`, `quotient_limit`: forward finite-difference quotient test function and convergence via `differenceLimit`.
- `disjoined_eventually_separate`: any `Disjoined` word becomes `Separate (p m)` and `Central (p m)` for all sufficiently large `m` along `p m → +∞`.
- `double_limit_zero`, `double_limit_eq`: iterated cutoff (`n → ∞`) then period (`m → ∞`) limit transfer with uniform-in-`n` defect `η m → 0`.
- `annulus_subseq`: Bolzano-Weierstrass subsequence extraction from `0 < c₀ ≤ ‖wm m‖ ≤ C₁` giving `w ≠ 0`.
- `flux_double_limit_zero`: uniform small-`r` iterated double-limit transfer for box fluxes.
- `discrete_gauss_box`, `discrete_gauss_localWard`: exact 4D discrete Gauss theorem on lattice boxes coupled to `Paper.SmearedWard.localWard`.

## Row-by-Row Breakdown

### Row 16 — `LimitData.momentum` (`TargetWardSubspace/MomentumFromFinite.lean`, 555 lines)
- **Exact target matched:** `MomentumOn W' M` (`Check182.match_row16_momentum`).
- **Proved theorems:** `momentumDefectAtOnM_of_finite`, `momentumAtOnM_of_beside`, `momentumOn_of_periods`, `momentumOn_of_finite_subseq`.
- **Quantifier order & `M`-restriction:** `∀ u u' v f χ σ, LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') → HasCompactSupport χ → (∀ x ∈ tsupport f, ∀ᶠ x' in 𝓝 x, χ x' = 1) → (∀ e ∈ u ++ u', Disjoint (tsupport χ) (tsupport e.2)) → ∃ η, η → 0 ∧ ∀ᶠ i, ∀ᶠ n, ‖…‖ ≤ η i`. Requires no `WordLaws`; accepts an optional period subsequence `t : ℕ → ℕ` and uses discrete `quotientTest` on both `χ` (via `slotNode` on a compact shell around `tsupport χ \ thickening (r1/2) (tsupport f)`) and `f` (via `quotient_limit`).
- **Open:** finite-cutoff translation Ward defect estimate beside words of `M`, and existence/reading of the lattice stress tensor `Θ` / `T n` (`StressReadOnM`, `FiniteMomentumBreakingOnM`).

### Row 17 — `LimitData.laws.conserved` (`TargetWardSubspace/ConservedOnM.lean`, 591 lines)
- **Exact target matched:** `∀ α, NullOn W' M (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))` inside `LowerLaws` (`Check182.match_row17_row19_lowerLaws`).
- **Proved theorems:** `currentReadOnMFromRows`, `finiteStepOnM`, `conservedFromBreakingOnM`, `at_slot_onM_tendsto`, `conservedFromPeriodsOnM`, `conservedOnM_of_breaking_subseq`.
- **Addresses all four points of `Remaining.lean`:**
  1. `CurrentReadOnM` and `BreakingVanishesOnM` are asked strictly beside outside words with `LabelsIn M`.
  2. `SmoothFieldsOnM` and `NearFieldsOnM` are asked strictly for labels in `M` (proved via direct `quietAdd`/`quietMul`/`quietSum`/`quietSmul`/`wrappedFar_onM` without constructing an auxiliary `Ops M` instance), plus parity stability `hMpar : ∀ v ∈ M, o.par v ∈ M`.
  3. `conservedOnM_of_breaking_subseq` accepts a further subsequence `t : ℕ → ℕ` of periods and `W`-adapted coefficients `(z, y)` and `(a, b, zz, yy)`.
  4. `at_slot_onM_tendsto` preserves `LabelsIn M` at every parity swap and accepts vanishing period-level defects (`ConservedDefectVanishesOnM`).
- **Open:** Step 25 breaking estimate `BreakingVanishesOnM`, renormalization reading `CurrentReadOnM`, `SmoothFieldsOnM`, `NearFieldsOnM`, and `hMpar`.

### Row 18 — `LimitData.algebra` (`TargetWardSubspace/AlgebraFromFinite.lean`, 310 lines)
- **Exact target matched:** `AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α))` (`Check182.match_row18_algebra`).
- **Proved theorems:** `algebraOn_of_periods`, `algebraOn_of_finite_direct`, `algebraOn_of_finite_difference`.
- **Quantifier order & `M`-restriction:** `∀ α β u u' v f, LabelsIn M (u ++ (v, f) :: u') → Disjoined (u ++ (v, f) :: u') → ∃ η, η → 0 ∧ ∀ᶠ m, ∀ᶠ n, ‖…‖ ≤ η m`. Supports both direct label defect (with optional subsequence `t : ℕ → ℕ`) and lattice forward-difference-quotient form (`quotientTest f (p m / N m n) μ` passed through `quotient_limit` and non-circular `WardPeriods.parts_word`).
- **Open:** finite-cutoff commutator/variation breaking and contact estimates beside words of `M`.

### Row 19 — `LimitData.laws.{w_ne, upper, lower}` (`TargetWardSubspace/UpperLowerFromFinite.lean`, 278 lines)
- **Exact target matched:** `w ≠ 0`, `∀ α, NullOn W' M (δ α (j (unit (.bilinear true))) - w • j (varied α))`, and `∀ α, NullOn W' M (δ α (j (unit (.bilinear false))))` inside `LowerLaws` (`Check182.match_row17_row19_lowerLaws`).
- **Proved theorems:**
  - Exact finite-lattice identities directly from `Paper.step24`: `gamma_mul_half_false`, `gamma_mul_half_true`, `lattice_variation_bilinear_false` (identically `0` on every finite lattice `N`), `lattice_variation_bilinear_true`.
  - Exact continuum gamma identity `timed_varied_eq` with factor `(if ρ = 3 then 1 else I) * (if σ = 3 then 1 else I)` (`timeFactor` cancels identically between both sides).
  - Limit transfers: `upperLowerFromFinite_annulus` (extracts a convergent subsequence with `w ≠ 0` from `0 < c₀ ≤ ‖wm m‖ ≤ C₁`), `upperLowerFromFinite` (fixed limit `w` with `c₀ ≤ ‖wm m‖`), `word_sub_smul_of_periodic`.
- **Quantifier order & `M`-restriction:** strictly `LabelsIn M (u ++ u')` and `Disjoined (u ++ (0, f) :: u')`.
- **Open:** finite-cutoff gluino-variation breaking/renormalization estimates beside words of `M`, and uniform lower/upper annulus bounds on the ratio `wm m`.

### Row 20 — `LimitData.variation.antisymmetric` (`TargetWardSubspace/AntisymmetricFromFinite.lean`, 465 lines)
- **Exact target matched:** `∀ μ ν, NullOn W' M (variationTensor o j δ z y μ ν - variationTensor o j δ z y ν μ - ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ))` inside `LowerVariation` (`Check182.match_row20_row21_lowerVariation`).
- **Proved theorems:** `currentOf_eq_linear`, `variationTensor_eq_sesquilinear`, `antisymmPart_eq_sesquilinear`, `antisymmetricOnM_of_periods`, `antisymmetricOnM_of_finite_direct`, `antisymmetricOnM_of_finite_difference`.
- **Key precision note caught by Lean:** because `Ops.star : V →ₛₗ[starRingEnd ℂ] V` is conjugate-linear, `variationTensor` (and `stressOf` / `antisymmPart`) is **sesquilinear** in `(z, y)` — `ℂ`-linear in its `δ* J` term (`antisymmHol`) and conjugate-linear in its `δ J*` term (`antisymmConj`). Both `antisymmetricOnM_of_periods` and `antisymmetricOnM_of_finite_direct` handle the exact 4-term `(z, y, conj z, conj y)` decomposition via `Complex.continuous_conj`.
- **Open:** finite-cutoff antisymmetry/curl breaking estimate beside words of `M`.

### Row 21 — `LimitData.flux.flux` and `LimitData.variation.spin` (`TargetWardSubspace/FluxSpinFromFinite.lean`, 403 lines)
- **Exact targets matched:** `UpperFluxLaws` (`Check182.match_row21_upperFluxLaws`) and `LowerVariation.spin` (`Check182.match_row20_row21_lowerVariation`).
- **Proved theorems:** `stressOf_eq_sesquilinear`, `exists_box_radius`, `boxFlux_tendsto_of_dom`, `spinFlux_tendsto_of_dom`, `flux_of_finite`, `flux_of_discrete_gauss_ward` (coupling `Paper.SmearedWard.localWard` through `discrete_gauss_localWard`), `spin_of_finite`.
- **Quantifier order:** separated injective configurations `Function.Injective x`, uniform small-`r` vanishing boundary/contact/breaking error: `∀ η > 0, ∃ r₁ ∈ Ioo 0 r₀, ∀ r ∈ Ioo 0 r₁, ∀ᶠ m, ∀ᶠ n, ‖Fmn m n r - tmn m n‖ ≤ η`.
- **Open:** finite-cutoff box-flux / contact / remainder bounds, face-point convergence, and uniform dominated face bounds (`boxFlux_tendsto_of_dom` / `spinFlux_tendsto_of_dom`).

## Verification Status

- **Toolchain & host:** `pro5kvrdma6` (`VM-32-2-ubuntu`, 384 vCPU, ~1.1 TiB RAM available), Lean 4.32.0 (`8c9756b28d64dab099da31a4c09229a9e6a2ef35`), `CUDA_VISIBLE_DEVICES=""`, `LEAN_ABORT_ON_PANIC=1`, `--trust=0`, `-DwarningAsError=true` on all local modules, `BUILD_JOBS=120`.
- **Closure:** 89 modules (`8` local `src` + `81` upstream compiled from source — `TargetReconstruction` from `origin/main` and `Paper.SmearedWard` from `2f7ea5f5`), `Missing non-lib modules: []`, `LEAN_PATH` strictly `work182_wardsub/oleans` + math library dirs (no `avgtree`, no `exact177`).
- **Build (`build182_r11.log`):** `SUMMARY: built=4/4 skipped=85 failed=0 blocked=0 elapsed=14.1s` — `ALL MODULES PASSED!`.
- **Forbidden tokens (`src/`):** 0 code hits (only English word `axiom` inside `Check182.lean:14` docstring).
- **`#print axioms` (`logs/Check182.log`):** 49/49 exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **`leanchecker -v --fresh Check182` (`logs/leanchecker182_fresh.log`):** **EXIT 0** — `replaying Check182 with --fresh`, wall time `21:05.83` (`1262.36s` user / `3.37s` sys, `99%` CPU), max RSS `8,427,044 kbytes` (~`8.04 GiB`).
- **Logs archived locally:** `src182/logs/{build182_r11.log, leanchecker182_fresh.log, Check182.log, TargetWardSubspace.*.log}`.
- **Paths:**
  - Remote: `/data/guoshaoyang/susy-lean-verify-xu21-20261228-0151/target150/work182_wardsub/`
  - Local: `/Users/guoshaoyang/Desktop/workdir/Ideas/susy-dot-verifications/remote-runs/astra-side-1229-2203/priority/target150/src182/`
