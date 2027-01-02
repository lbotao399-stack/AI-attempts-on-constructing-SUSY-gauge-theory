# Rows 16–21 in Lean 4.32: closed Ward-row limit transfers restricted to `M`

Adjoint overlap, N = 1 SU(2). Related to [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639) and [#2872](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2872).
Self-contained Lean 4.32.0 (`8c9756b28d64dab099da31a4c09229a9e6a2ef35`) package providing closed, non-circular finite-cutoff-to-period-to-continuum limit-transfer theorems for the 6 Ward rows (Rows 16–21) targeting the actual `TargetReconstruction` statements on `origin/main`, restricted strictly to words of the finite-dimensional subspace `M` for Rows 16–20 and separated configurations / shrinking boxes for Row 21.

## Scope boundaries (what this does and does NOT claim)

- **Closed limit transfers only.** Every exported theorem is proved with `--trust=0`, `-DwarningAsError=true` on all local modules, and standard Lean axioms `[propext, Classical.choice, Quot.sound]` only (49/49 queries, 0 code hits in forbidden-token scan).
- **No Ward row is claimed unconditionally closed.** Finite-cutoff lattice Ward, breaking, renormalization reading, contact, defect, annulus-bound, and dominated face-bound estimates remain **open** for each row (see the *Open* notes below). This directory grants no Step `T` credit, no unconditional `Paper.SuperYangMills`, no mass gap, no score change, and no ledger update.
- `BareListInputs` does not exist on `origin/main` (`143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` / `3bb2a6dbb24a135afebacba0242efada119c80d9`); `TargetReconstruction.LimitData` is the actual structure assembled by `Check182.check_limitData_assemble`.
- [WARD_SUBSPACE_SUMMARY.md](WARD_SUBSPACE_SUMMARY.md) is preserved verbatim as the earlier 89-module `work182_wardsub` (`Check182`, `pro5kvrdma6`) summary. The authoritative verification for this pinned package (`public182`, root module `Check`, 216-module closure including `project/*` and `Paper.TargetTests`) is the `exact182` / `proof182` / `kernel-exact182` receipt suite on `pro5kvrdma5` recorded below.

## Contents and vendored upstream policy

| Path | Lines | SHA-256 / Role |
| --- | ---: | --- |
| [TargetWardSubspace/Common.lean](TargetWardSubspace/Common.lean) | 579 | `7a8706ded83d225618c922cad20f93d34242bd0d42057e86344d264250dcaf35` — shared helpers (`insertion_apply`, `quotientTest_spec`, `quotient_limit`, `disjoined_eventually_separate`, `double_limit_zero`, `double_limit_eq`, `annulus_subseq`, `flux_double_limit_zero`, `discrete_gauss_box`, `discrete_gauss_localWard`) |
| [TargetWardSubspace/MomentumFromFinite.lean](TargetWardSubspace/MomentumFromFinite.lean) | 555 | `78338106eb9e43e505674197debfb6e907017736a7b347f91eeabdf1f02c68c5` — Row 16 (`LimitData.momentum`) |
| [TargetWardSubspace/ConservedOnM.lean](TargetWardSubspace/ConservedOnM.lean) | 591 | `a1f0cddbbef2cd992232b8d4dad5484c6053c3e786bdd10d0fa9563f3041471a` — Row 17 (`LimitData.laws.conserved`) |
| [TargetWardSubspace/AlgebraFromFinite.lean](TargetWardSubspace/AlgebraFromFinite.lean) | 310 | `aa54df255ed59539c2347bcbfa9d2217af3b08cb4501bf295762b3d1133e62c3` — Row 18 (`LimitData.algebra`) |
| [TargetWardSubspace/UpperLowerFromFinite.lean](TargetWardSubspace/UpperLowerFromFinite.lean) | 278 | `0739824a6233fde44f6d4584153c556dd1743e2e9b301146cdc989c92aaeb713` — Row 19 (`LimitData.laws.{w_ne, upper, lower}`) |
| [TargetWardSubspace/AntisymmetricFromFinite.lean](TargetWardSubspace/AntisymmetricFromFinite.lean) | 465 | `b3e9ed24cbd9a24ea9f9d6894e77f0f6b773aba97c450a1813454450246c7ed8` — Row 20 (`LimitData.variation.antisymmetric`) |
| [TargetWardSubspace/FluxSpinFromFinite.lean](TargetWardSubspace/FluxSpinFromFinite.lean) | 403 | `e020cbe16de2d0d761feeef690462a6217ea14a27dfb4976745f91e2560cf75d` — Row 21 (`LimitData.flux.flux`, `LimitData.variation.spin`) |
| [Check.lean](Check.lean) | 217 | `378e0a9f3f452b1818b2cc350f7440b912fd6b1c67a246222a6803fbc72b564e` — 6 exact-type checks (`Check182.*`) including `check_limitData_assemble` |
| [declarations.tsv](declarations.tsv) | 49 | `fd4766682dbf5c7e5e2e18249e7f624f31a08f97644b4cc9d7358fe95f7d4a3f` — 49 axiom-queried declarations |
| [upstream.tsv](upstream.tsv) | 208 | `bc42e3c23345ea561701fa1a438f7bee08a6b8e30c649c84a8b1456565690f12` — 111 `research/` + 97 `project/` pins |
| [SHA256SUMS](SHA256SUMS) | 10 | `2c32ca7d3b2db65caaac6a0503c8ee4e492f5f4db56986af4360092634b6c5fb` — manifest verified by `verify.py` |
| [verify.py](verify.py) | 216 | Reproducible builder, hash verifier, axiom checker, and `leanchecker` runner |
| [research/Paper/SmearedWard.lean](research/Paper/SmearedWard.lean) | 215 | `45a324e1eae2026ad35b413db9486d43669e17bb37b82d1d3c735d76085aa9a4` — pinned verbatim from `origin/work/ward-smeared-check-20261230:paper/ward/SmearedWard.lean` (`2f7ea5f5a2d2d250825c5a08d88922b54c93a543`) |
| [WARD_SUBSPACE_SUMMARY.md](WARD_SUBSPACE_SUMMARY.md) | 98 | Earlier `work182_wardsub` note (archived verbatim) |

**Zero duplication of `origin/main` files:** only `research/Paper/SmearedWard.lean` (confirmed absent on `origin/main`) is vendored here. All 110 other `research/` entries in [upstream.tsv](upstream.tsv) match `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` byte-for-byte, with `0` diffs and `0` missing files against `origin/main` (`3bb2a6dbb24a135afebacba0242efada119c80d9`).

## Row-by-row summary (all 49 declarations in `declarations.tsv`)

| Row | Target field / `Check.lean` check | Module | Exported theorems | Open finite-cutoff inputs |
| --- | --- | --- | --- | --- |
| 16 | `LimitData.momentum : MomentumOn W' M` (`Check182.match_row16_momentum`) | `MomentumFromFinite.lean` | `momentumDefectAtOnM_of_finite`, `momentumAtOnM_of_beside`, `momentumOn_of_periods`, `momentumOn_of_finite_subseq` | `StressReadOnM`, `FiniteMomentumBreakingOnM` beside words of `M` (no `WordLaws` required; discrete `quotientTest` on both `χ` and `f`; optional subsequence `t`) |
| 17 | `LowerLaws.conserved` (`Check182.match_row17_row19_lowerLaws`) | `ConservedOnM.lean` | `currentReadOnMFromRows`, `finiteStepOnM`, `conservedFromBreakingOnM`, `at_slot_onM_tendsto`, `conservedFromPeriodsOnM`, `conservedOnM_of_breaking_subseq` | `BreakingVanishesOnM`, `CurrentReadOnM`, `SmoothFieldsOnM`, `NearFieldsOnM`, `hMpar : ∀ v ∈ M, o.par v ∈ M` |
| 18 | `LimitData.algebra : AlgebraOn W' M d δ (fun α => o.adjointVariation (δ α))` (`Check182.match_row18_algebra`) | `AlgebraFromFinite.lean` | `algebraOn_of_periods`, `algebraOn_of_finite_direct`, `algebraOn_of_finite_difference` | Finite-cutoff commutator/variation breaking and contact defect estimates beside words of `M` (direct and `quotientTest` + `WardPeriods.parts_word` forms) |
| 19 | `LowerLaws.{w_ne, upper, lower}` (`Check182.match_row17_row19_lowerLaws`) | `UpperLowerFromFinite.lean` | `gamma_mul_half_false`, `gamma_mul_half_true`, `lattice_variation_bilinear_false`, `lattice_variation_bilinear_true`, `timed_varied_eq`, `upperLowerFromFinite_annulus`, `upperLowerFromFinite`, `word_sub_smul_of_periodic` | Finite-cutoff gluino-variation breaking/renormalization estimates beside words of `M` and uniform annulus bounds `0 < c₀ ≤ ‖wm m‖ ≤ C₁` |
| 20 | `LowerVariation.antisymmetric` (`Check182.match_row20_row21_lowerVariation`) | `AntisymmetricFromFinite.lean` | `variationTensor_eq_sesquilinear`, `antisymmPart_eq_sesquilinear`, `antisymmetricOnM_of_periods`, `antisymmetricOnM_of_finite_direct`, `antisymmetricOnM_of_finite_difference` | Finite-cutoff antisymmetry/curl breaking estimate beside words of `M` |
| 21 | `UpperFluxLaws` (`Check182.match_row21_upperFluxLaws`) & `LowerVariation.spin` (`Check182.match_row20_row21_lowerVariation`) | `FluxSpinFromFinite.lean` | `stressOf_eq_sesquilinear`, `exists_box_radius`, `boxFlux_tendsto_of_dom`, `spinFlux_tendsto_of_dom`, `flux_of_finite`, `flux_of_discrete_gauss_ward`, `spin_of_finite` | Finite-cutoff box-flux / contact / remainder bounds, face-point convergence, and uniform dominated face bounds |

Full assembly check: `Check182.check_limitData_assemble : LimitData X W` confirms exact definitional compatibility of all 6 Ward rows with `TargetReconstruction.LimitData` on `origin/main`.

### Key mathematical details verified by Lean

- **Row 17 answers all four points of `TargetReconstruction/Statements/Remaining.lean`:**
  1. `CurrentReadOnM` and `BreakingVanishesOnM` are required strictly beside outside words with `LabelsIn M`.
  2. `SmoothFieldsOnM` and `NearFieldsOnM` are required strictly for labels in `M` (avoiding any auxiliary `Ops M` instance), plus parity stability `hMpar : ∀ v ∈ M, o.par v ∈ M`.
  3. `conservedOnM_of_breaking_subseq` accepts a further subsequence `t : ℕ → ℕ` of periods and `W`-adapted coefficients `(z, y)` and `(a, b, zz, yy)`.
  4. `at_slot_onM_tendsto` preserves `LabelsIn M` across every parity swap and accepts vanishing period-level defects (`ConservedDefectVanishesOnM`).
- **Row 19 exact `Paper.step24` identities:** `lattice_variation_bilinear_false` vanishes identically on every finite lattice `N`; `lattice_variation_bilinear_true` matches `-(β : ℂ) • ∑ ρ, ∑ σ, ∑ s, (gamma ρ * gamma σ) (Fin.castAdd 2 α) s • latticeField x U (.strength ρ σ s)`; `timed_varied_eq` records the exact continuum factor `(if ρ = 3 then 1 else I) * (if σ = 3 then 1 else I)` (`timeFactor` cancels between both sides). `upperLowerFromFinite_annulus` extracts a convergent subsequence with `w ≠ 0` from `0 < c₀ ≤ ‖wm m‖ ≤ C₁`.
- **Row 20 exact sesquilinearity:** because `Ops.star : V →ₛₗ[starRingEnd ℂ] V` is conjugate-linear, `variationTensor` (and `stressOf` / `antisymmPart`) is sesquilinear in `(z, y)` — `ℂ`-linear in its `δ* J` term and conjugate-linear in its `δ J*` term (`variationTensor_eq_sesquilinear`, `antisymmPart_eq_sesquilinear`, `stressOf_eq_sesquilinear`). Both `antisymmetricOnM_of_periods` and `antisymmetricOnM_of_finite_direct` handle the exact 4-term `(z, y, conj z, conj y)` decomposition via `Complex.continuous_conj`.
- **Row 21 `Paper.SmearedWard.localWard` bridge:** `discrete_gauss_localWard` and `flux_of_discrete_gauss_ward` couple the exact 4D discrete Gauss theorem on `Lattice N` directly to `Paper.SmearedWard.localWard` (using the vendored [research/Paper/SmearedWard.lean](research/Paper/SmearedWard.lean)).

## Reproduce

1. Build a merged `--research` directory containing the 110 files from `143b02dca0fe8ce575dfdce06e28e3d7daddbf3b` listed in [upstream.tsv](upstream.tsv) (all identical on `3bb2a6dbb24a135afebacba0242efada119c80d9`) plus `research/Paper/SmearedWard.lean` from this directory (SHA-256 `45a324e1eae2026ad35b413db9486d43669e17bb37b82d1d3c735d76085aa9a4`).
2. Supply `--project` containing the 97 `Paper.*`/`YM.*` modules pinned in [upstream.tsv](upstream.tsv) and `--mathlib` pointing to a full Lean 4.32.0 Mathlib cache (`lake-manifest.json` SHA-256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).
3. Source-only check (no Lean build):
   ```sh
   python3 -IB -W error verify.py --sources-only
   python3 -IB -W error verify.py --sources-only --research /path/to/merged-research
   ```
4. Full 216-module build and kernel replay (`exact182` stock `Paper.TargetTests` + `proof182` `--explicit-entries --fresh`):
   ```sh
   python3 -IB -W error verify.py --project /path/to/project --research /path/to/merged-research --mathlib /path/to/mathlib --lean /path/to/lean --jobs 80 --out exact182
   python3 -IB -W error verify.py --project /path/to/project --research /path/to/merged-research --mathlib /path/to/mathlib --lean /path/to/lean --jobs 80 --out proof182 --explicit-entries --fresh
   leanchecker -v --fresh Check   # inside exact182 with matching LEAN_PATH
   ```

## Verification receipts (`pro5kvrdma5`, Lean 4.32.0)

- **Toolchain:** `Lean (version 4.32.0, x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release)`.
- **Closure:** 216 modules (8 local + 111 `research/` + 97 `project/*`), 6 exact-type checks, **49/49** axiom queries strictly `[propext, Classical.choice, Quot.sound]`.
- **`CHECK_LOG_IDENTICAL=OK`:** `exact182/logs/Check.log` and `proof182/logs/Check.log` are byte-identical (`rc=0` on all runs).
- **Timings & peak RSS:**
  - `exact182`: `9:27.20` (`1899.66s` user / `330.06s` sys), max RSS `6,867,464` kB, exit `0`.
  - `kernel-exact182` (`leanchecker -v --fresh Check`): `38:43.05` (`2313.03s` user / `9.90s` sys), max RSS `8,421,660` kB, exit `0` (`replaying Check with --fresh`).
  - `proof182` (`--explicit-entries --fresh`): `46:42.68` (`4106.95s` user / `326.74s` sys), max RSS `8,422,884` kB, exit `0`.
  - Total `joint182` wall (`exact182` followed by `kernel-exact182`, in parallel with `proof182`): `2891s` (`48m11s`).
- **Hashes:**
  - `MANIFEST` (`SHA256SUMS`): `2c32ca7d3b2db65caaac6a0503c8ee4e492f5f4db56986af4360092634b6c5fb`
  - `exact182/SHA256SUMS`: `8590e6d71a5a9323ffecc526c71d0fd01bb34f2463edd4daaf243745f8413d63`
  - `proof182/SHA256SUMS`: `53357d82ec73955cf5b020f5268d7fdfa95985bd95d01ff9c1dda66629c632c0`
  - `kernel-exact182/RECEIPT`: `de2e1e439b5d6bf08c9dcc6734acebbffa99261a9253a4adf016417bd572a012`
- **Byte-identity:** `8/8` local `.olean`s and `215/216` closure `.olean`s are byte-identical between `exact182` and `proof182`. The sole difference is `Paper/TargetTests.olean` (stock upstream vs `--explicit-entries`, which replaces two `simp [sigma,pauli` calls at lines 97/240 with explicit `cons_val_{zero,one,two,three}` rules so `LEAN_ABORT_ON_PANIC=1` stays enabled):
  - `exact182`: `a5c81bbe9394614fe3eaca5c0203037efce2164a9fef85f2a8fcb02cb64a6307  Paper/TargetTests.olean`
  - `proof182`: `ec4d0857f8eaa5aca4867650d2f88b488a5e63ba8845aceaf59862b3bb886851  Paper/TargetTests.olean`
- **Local `.olean` SHA-256 (`local-exact182`, identical in `local-proof182`):**
  ```text
  f061438517312bb28a0441b3fa6fb29e7471dfc2d0ef161e6deb5d719d369ae6  Check.olean
  5ef1623cc749027a8e850216467c5d7a9ca029026ad3918fc1b22d7760302caf  TargetWardSubspace/AlgebraFromFinite.olean
  0350459b9b2ca83a258e42d48b17212c732424513a56ef127bef6a58e3901c9b  TargetWardSubspace/AntisymmetricFromFinite.olean
  b63073ca4c38dd04c21e334c9e5f7520c5ee2ea41b2aee86e23046d37ce080a8  TargetWardSubspace/Common.olean
  69fc5692fadcaf91185e23cb5623b271c2476038d68e5e87f7f32452f64d4e71  TargetWardSubspace/ConservedOnM.olean
  9fef337f10c19be52233c4b98642ef6a230d544470a8e0aea6eb616489140aa5  TargetWardSubspace/FluxSpinFromFinite.olean
  d6d80d166c1183e2a0ef8c19b78c7e6c902f2e56e1c5afdc408d610fc83063b4  TargetWardSubspace/MomentumFromFinite.olean
  1b51129bbfedcbb23b26814269f34baaba5be41545509c6eb0051c732a085aa5  TargetWardSubspace/UpperLowerFromFinite.olean
  ```
- **Forbidden-token scan (`sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, `native_decide`, `sorryAx`):** `0` code hits across all 8 local `.lean` files (only raw comment hit: the English word `axiom` in the `Check.lean:14` module docstring) and `0` raw/code hits in `research/Paper/SmearedWard.lean`.
