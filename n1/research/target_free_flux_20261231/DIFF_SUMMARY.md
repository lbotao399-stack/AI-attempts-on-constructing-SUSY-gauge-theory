# Worker 31 (`FreeFlux173`) — Exact Diff Summary vs `origin/main`

- **Target cluster**: Packet 232 (`ActualFreeCovarianceDerivatives432`, `ActualFreeTKernel432`, `ActualFreeZRegistration432`, `ActualFreeTRegistration432`, `ActualFreeSConservation432`, `ActualFreeLocalFlux432`, `ActualFreeSeparatedIBP432`, `ActualFreeWickKernelBind432`) + Packet 227 (`ActualFreeChargeRows432`, `ActualFreeCliffordRows432`) over self-contained `ChargeCalibration/*` + `TargetFreeFlux/*` support + `GoT.Defs`.
- **Build & verification nodes**: `pro5kvrdma3` (final fix on `ActualFreeLocalFlux432.lean`, 37/37 `.olean`s), `pro5kvrdma4` (full self-contained from-source dual build `exact173`/`proof173` + `--fresh` kernel replay, Lean `4.32.0`, `--trust=0`, `-DwarningAsError=true` on all 10 `TargetFreeFlux.ActualFree*432` + `Check`, `LEAN_ABORT_ON_PANIC=1` on all 39 closure modules).
- **Statement preservation**: Exact theorem statements preserved across all 10 `TargetFreeFlux.ActualFree*432` modules (zero weakening, zero missing or extra declarations). The only syntactic identifier/type adjustments required by Lean 4.32 are: renaming reserved keyword `partial` -> `partialDeriv`, explicit `Matrix.of` wrapping on `(fun a b => ...)` matrix terms (definitionally identical), and unused-binder `_hx` in `curvature_bianchi_row`.
- **Final Worker 31 fix (`TargetFreeFlux/ActualFreeLocalFlux432.lean`)**: Replaced deprecated `SchwartzMap.sub_apply` with `sub_apply` (eliminating warning-as-error) and flipped `rw [Finset.sum_sub_distrib]` to `rw [← Finset.sum_sub_distrib]` in `localFlux_sub`.

## Summary Table — `TargetFreeFlux/` (16 files)

| File | Role | `origin/main` Path | Lines Changed |
|---|---|---|---|
| `TargetFreeFlux/ActualFreeCovarianceDerivatives432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeCovarianceDerivatives432.lean` | +219 / -91 |
| `TargetFreeFlux/ActualFreeTKernel432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeTKernel432.lean` | +194 / -65 |
| `TargetFreeFlux/ActualFreeZRegistration432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeZRegistration432.lean` | +35 / -25 |
| `TargetFreeFlux/ActualFreeTRegistration432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeTRegistration432.lean` | +36 / -24 |
| `TargetFreeFlux/ActualFreeSConservation432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeSConservation432.lean` | +188 / -66 |
| `TargetFreeFlux/ActualFreeLocalFlux432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeLocalFlux432.lean` | +5 / -7 |
| `TargetFreeFlux/ActualFreeSeparatedIBP432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeSeparatedIBP432.lean` | +20 / -15 |
| `TargetFreeFlux/ActualFreeWickKernelBind432.lean` | TARGET (Packet 232) | `n1/research/native_referee_source_packet232_20261231/ActualFreeWickKernelBind432.lean` | +53 / -48 |
| `TargetFreeFlux/ActualFreeChargeRows432.lean` | TARGET (Packet 227) | `n1/research/native_referee_source_packet227_20261231/ActualFreeChargeRows432.lean` | +92 / -16 |
| `TargetFreeFlux/ActualFreeCliffordRows432.lean` | TARGET (Packet 227) | `n1/research/native_referee_source_packet227_20261231/ActualFreeCliffordRows432.lean` | +61 / -9 |
| `TargetFreeFlux/FreeGaussianPoint.lean` | Support (Packet 150) | `n1/research/native_referee_source_packet150_20261231/u10-radial-producer/FreeGaussianPoint.lean` | +10 / -15 |
| `TargetFreeFlux/FreeGaussianData.lean` | Support (Packet 153) | `n1/research/native_referee_source_packet153_20261231/u10-radial-producer/FreeGaussianData.lean` | +27 / -43 |
| `TargetFreeFlux/FreeGaussianSmooth.lean` | Support (Packet 162) | `n1/research/native_referee_source_packet162_20261231/FreeGaussianSmooth.lean` | +28 / -39 |
| `TargetFreeFlux/Base.lean` | Support (Consolidated) | (consolidated base definitions: spin matrices, Letter/Factor/Raw/R4/profile) | 97 lines |
| `TargetFreeFlux/FreeCalibrationBase.lean` | Support (Consolidated) | (consolidated ActualFreeWords432 + ActualFreeSmear432 from packet227) | 399 lines |
| `TargetFreeFlux/RadialRawCore.lean` | Support (Consolidated) | (consolidated minimal RadialRawExpansion core from packet150) | 59 lines |

## Summary Table — `ChargeCalibration/` (21 files)

All 21 `ChargeCalibration/*.lean` modules derive from `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/*.lean` with `#print axioms` footer lines stripped (and minor Lean 4.32 tactic adjustments in `FreeKernel.lean` and `Spin.lean`, plus redundant `ring` removal in `Calibration.lean` / `FrameChange.lean` etc. for clean compilation).

| File | `origin/main` Path | Lines Changed |
|---|---|---|
| `ChargeCalibration/Calibration.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Calibration.lean` | +0 / -5 |
| `ChargeCalibration/Clifford.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Clifford.lean` | +0 / -4 |
| `ChargeCalibration/Current.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Current.lean` | +0 / -3 |
| `ChargeCalibration/Flux.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Flux.lean` | +0 / -4 |
| `ChargeCalibration/FrameChange.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/FrameChange.lean` | +0 / -7 |
| `ChargeCalibration/FreeInput.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/FreeInput.lean` | +0 / -5 |
| `ChargeCalibration/FreeKernel.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/FreeKernel.lean` | +18 / -15 |
| `ChargeCalibration/Mixing.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Mixing.lean` | +0 / -4 |
| `ChargeCalibration/Normal.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Normal.lean` | +0 / -3 |
| `ChargeCalibration/Normalization.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Normalization.lean` | +0 / -6 |
| `ChargeCalibration/Reference.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Reference.lean` | +0 / -6 |
| `ChargeCalibration/Reflection.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Reflection.lean` | +0 / -4 |
| `ChargeCalibration/Relative.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Relative.lean` | +0 / -3 |
| `ChargeCalibration/Sandwich.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Sandwich.lean` | +0 / -3 |
| `ChargeCalibration/Smear.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Smear.lean` | +0 / -5 |
| `ChargeCalibration/SmearedCurrent.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/SmearedCurrent.lean` | +0 / -3 |
| `ChargeCalibration/SmearedPair.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/SmearedPair.lean` | +0 / -4 |
| `ChargeCalibration/Spin.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Spin.lean` | +1 / -5 |
| `ChargeCalibration/Stability.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/Stability.lean` | +0 / -3 |
| `ChargeCalibration/WickCurrent.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/WickCurrent.lean` | +0 / -4 |
| `ChargeCalibration/WickPair.lean` | `n1/research/lattice_gap_charge_calibration_20261230/ChargeCalibration/WickPair.lean` | +0 / -4 |

## Key Unified Diff: `TargetFreeFlux/ActualFreeLocalFlux432.lean`

### `TargetFreeFlux/ActualFreeLocalFlux432.lean` (TARGET (Packet 232))

```diff
--- origin/main:n1/research/native_referee_source_packet232_20261231/ActualFreeLocalFlux432.lean
+++ TargetFreeFlux/ActualFreeLocalFlux432.lean
@@ -1,5 +1,5 @@
-import ActualFreeSConservation432
-import ActualFreeChargeRows432
+import TargetFreeFlux.ActualFreeSConservation432
+import TargetFreeFlux.ActualFreeChargeRows432
 import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
 
 /-! Localized separated free current flux. Cutoff independence
@@ -25,7 +25,7 @@
     localFlux f K=0 := by
   unfold localFlux
   simp_rw [separated_IBP f _ hf s hs hfs (hK _) _]
-  rw [Finset.sum_neg_distrib,←integral_finset_sum]
+  rw [Finset.sum_neg_distrib,←integral_finsetSum]
   · rw [show (∫ x, ∑ μ : Fin 4, f x*fderiv ℝ (K μ) x
           (EuclideanSpace.single (μ+1) 1))=0 from by
       calc
@@ -49,8 +49,8 @@
     (hg : ∀ μ,Integrable (fun x=>profile [μ] g x*K μ x)) :
     localFlux (f-g) K=localFlux f K-localFlux g K := by
   unfold localFlux
-  simp only [profile,List.foldr_cons,List.foldr_nil,map_sub,SchwartzMap.sub_apply,sub_mul]
-  rw [Finset.sum_sub_distrib]
+  simp only [profile,List.foldr_cons,List.foldr_nil,map_sub,sub_apply,sub_mul]
+  rw [← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro μ _
   exact integral_sub (hf μ) (hg μ)
@@ -72,5 +72,3 @@
 end
 end ChargeCalibration
 
-#print axioms ChargeCalibration.localFlux_zero
-#print axioms ChargeCalibration.localFlux_cutoff_independent
```

## Summary of Lean 4.32 Adaptations Across Target Modules

- **Import prefixing**: Standalone flat imports (`import ActualFree...`) prefixed with `TargetFreeFlux.` to place the cluster in a clean module namespace.
- **Footer `#print axioms` removal**: All trailing `#print axioms` lines removed from library modules; axiom auditing is centralized in `public173/Check.lean` via `declarations.tsv`.
- **Mathlib 4.32 API updates**: `integral_finset_sum` -> `integral_finsetSum`, `SchwartzMap.sub_apply` -> `sub_apply`, `rw [← Finset.sum_sub_distrib]` in `localFlux_sub`, explicit `Matrix.of` wrappers, `partial` -> `partialDeriv` keyword rename, `HasDerivAt.fun_add`/`fun_sub`/`fun_mul`/`fun_div`/`fun_pow`/`fun_sum` & explicit `Finset.sum_comm`/`field_simp`/`ring` replacements for changed `simp` normal forms.
