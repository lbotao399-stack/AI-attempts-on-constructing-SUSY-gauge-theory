import TargetFreeFlux.ActualFreeCliffordRows432
import TargetFreeFlux.ActualFreeChargeRows432
import TargetFreeFlux.ActualFreeSeparatedIBP432
import TargetFreeFlux.ActualFreeWickKernelBind432
import TargetFreeFlux.ActualFreeCovarianceDerivatives432
import TargetFreeFlux.ActualFreeTKernel432
import TargetFreeFlux.ActualFreeZRegistration432
import TargetFreeFlux.ActualFreeTRegistration432
import TargetFreeFlux.ActualFreeSConservation432
import TargetFreeFlux.ActualFreeLocalFlux432

/-!
# Verification Client (`TargetFreeFlux` — Packet 232 & Packet 227)

Checks headline theorem signatures across all 10 `TargetFreeFlux.ActualFree*432`
modules (`ActualFreeCliffordRows432`, `ActualFreeChargeRows432`,
`ActualFreeSeparatedIBP432`, `ActualFreeWickKernelBind432`,
`ActualFreeCovarianceDerivatives432`, `ActualFreeTKernel432`,
`ActualFreeZRegistration432`, `ActualFreeTRegistration432`,
`ActualFreeSConservation432`, `ActualFreeLocalFlux432`) via `example`.
-/

set_option autoImplicit false
noncomputable section

namespace FreeFluxClient
open GoT LatticeGap MeasureTheory Set
open LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01 XuGap.ActualU2ChargeOrientation
open ChargeCalibration
open scoped BigOperators ContDiff Matrix

/-! ## 1. `TargetFreeFlux.ActualFreeCliffordRows432` -/

example (d : CurvDerivative) :
    Sfirst d =
      -(∑ ν, maxwellRows d ν • gammaSpin ν) +
      ∑ t, bianchiRows d t •
        (gammaSpin (tripleFirst t) * gammaSpin (tripleSecond t) * gammaSpin (tripleThird t)) :=
  Sfirst_factor d

example (d : CurvDerivative)
    (hM : ∀ ν, maxwellRows d ν = 0)
    (hB : ∀ t, bianchiRows d t = 0) :
    Sfirst d = 0 :=
  Sfirst_zero d hM hB

example (d : CurvDerivative) (F : Fin 6 → ℂ) (X : Dirac)
    (dX : Fin 4 → Dirac)
    (hM : ∀ ν, maxwellRows d ν = 0)
    (hB : ∀ t, bianchiRows d t = 0)
    (hX : ∑ μ, gammaSpin μ * dX μ = 0) :
    Sfirst d * X + Ssecond F dX = 0 :=
  literal_S_divergence d F X dX hM hB hX

/-! ## 2. `TargetFreeFlux.ActualFreeChargeRows432` -/

example (a b : Fin 2) (p : Fin 6) (d : CurvDerivative) :
    curvAnti a b p d - 16 * (∑ μ, oldT μ a b * d μ p) =
      ∑ t, curvResidual a b p t * bianchiRows d t :=
  curvAnti_factor a b p d

example (a b : Fin 2) (β : Fin 4) (d : Fin 4 → Fin 4 → ℂ) :
    spinAnti a b β d - 16 * (∑ μ, oldT μ a b * d μ β) =
      ∑ t, spinResidual a b β t * diracRows d t :=
  spinAnti_factor a b β d

example (a b : Fin 2) (p : Fin 6)
    (d : CurvDerivative) (h : ∀ t, bianchiRows d t = 0) :
    curvAnti a b p d = 16 * (∑ μ, oldT μ a b * d μ p) :=
  literal_free_anticommutator_curv a b p d h

example (a b : Fin 2) (β : Fin 4)
    (d : Fin 4 → Fin 4 → ℂ) (h : ∀ t, diracRows d t = 0) :
    spinAnti a b β d = 16 * (∑ μ, oldT μ a b * d μ β) :=
  literal_free_anticommutator_spin a b β d h

/-! ## 3. `TargetFreeFlux.ActualFreeSeparatedIBP432` -/

example (f : Test) (K : E4 → ℂ)
    (hf : HasCompactSupport f) (s : Set E4) (hs : IsOpen s)
    (hfs : tsupport f ⊆ s) (hK : ContDiffOn ℝ ∞ K s) (μ : Fin 4) :
    (∫ x, profile [μ] f x * K x) =
      -(∫ x, f x * fderiv ℝ K x (EuclideanSpace.single (μ + 1) 1)) :=
  separated_IBP f K hf s hs hfs hK μ

example (f : Test) (hf : HasCompactSupport f)
    (K : E4 → ℂ) (hK : ContDiffOn ℝ ∞ K {x | x ≠ 0})
    (y : E4) (hy : y ∉ tsupport f) (μ : Fin 4) :
    (∫ x, profile [μ] f x * K (x - y)) =
      -(∫ x, f x * fderiv ℝ K (x - y) (EuclideanSpace.single (μ + 1) 1)) :=
  difference_IBP f hf K hK y hy μ

example (p : ActualFreePair) (K : E4 → ℂ)
    (hsep : Disjoint (tsupport p.g) (tsupport p.gp))
    (hK : ContDiffOn ℝ ∞ K {x | x ≠ 0}) (μ : Fin 4)
    (D : E4 → ℂ) (hD : ∀ x, D x = fderiv ℝ K x (EuclideanSpace.single (μ + 1) 1))
    (hmeas : Measurable D) (hi : Integrable D p.separation.law)
    (h1 : Integrable (fun xy : E4 × E4 => profile [μ] p.g xy.1 * p.gp xy.2 * K (xy.1 - xy.2)))
    (h2 : Integrable (fun xy : E4 × E4 => p.g xy.1 * p.gp xy.2 * D (xy.1 - xy.2))) :
    (∫ xy : E4 × E4, profile [μ] p.g xy.1 * p.gp xy.2 * K (xy.1 - xy.2)) =
      -(∫ x, D x ∂p.separation.law) :=
  derivative_difference_smear p K hsep hK μ D hD hmeas hi h1 h2

/-! ## 4. `TargetFreeFlux.ActualFreeWickKernelBind432` -/

example (x : Fin 2 → R4) (α β γ δ : Fin 4) :
    (∑ c : Fin 3, ∑ d : Fin 3,
      wickRec x 4 [oldGluinoTag 0 α c, oldGluinoTag 0 β c,
                   oldGluinoTag 1 γ d, oldGluinoTag 1 δ d]) =
      3 * (-spinorKernel α γ (x 0 - x 1) * spinorKernel β δ (x 0 - x 1) +
        spinorKernel α δ (x 0 - x 1) * spinorKernel β γ (x 0 - x 1)) :=
  old_pair_color_sum x α β γ δ

example (x : Fin 2 → R4) (ρ σ τ υ α β : Fin 4) (c d : Fin 3) :
    wickRec x 4 [oldCurvTag 0 ρ σ c, oldGluinoTag 0 α c,
                 oldCurvTag 1 τ υ d, oldGluinoTag 1 β d] =
      if c = d then curvatureKernel ρ σ τ υ (x 0 - x 1) *
        spinorKernel α β (x 0 - x 1) else 0 :=
  old_current_pair_recurrence x ρ σ τ υ α β c d

example (x y : E4) :
    (∑ c : Fin 3, ∑ d : Fin 3,
      wickRec (![oldCoords x, oldCoords y]) 4
        [oldGluinoTag 0 0 c, oldGluinoTag 0 1 c, oldGluinoTag 1 2 d, oldGluinoTag 1 3 d]) =
      bilinearPair (crossPair (1 / Real.pi ^ 2) (x - y)) :=
  old_bilinear_pair x y

example (x y : E4) :
    pointRaw (![x, y]) (![rawB 0 1, rawB 2 3]) =
      bilinearPair (crossPair (1 / Real.pi ^ 2) (x - y)) :=
  actual_free_B12_point x y

/-! ## 5. `TargetFreeFlux.ActualFreeCovarianceDerivatives432` -/

example (x : R4) (hx : normSq x ≠ 0) (μ ν ρ : Fin 4) :
    partialDeriv μ (partialDeriv ν (partialDeriv ρ scalar)) x = greenThird x μ ν ρ :=
  scalar_third x hx μ ν ρ

example (x : R4) (hx : normSq x ≠ 0) (μ ρ σ τ υ : Fin 4) :
    partialDeriv μ (curvatureKernel ρ σ τ υ) x = curvatureFirst x μ ρ σ τ υ :=
  curvature_first x hx μ ρ σ τ υ

example (x : R4) (hx : normSq x ≠ 0) (σ τ υ : Fin 4) :
    ∑ μ : Fin 4, curvatureFirst x μ μ σ τ υ = 0 :=
  curvature_maxwell_row x hx σ τ υ

example (x : R4) (hx : normSq x ≠ 0) (a b c τ υ : Fin 4) :
    curvatureFirst x a b c τ υ + curvatureFirst x b c a τ υ +
      curvatureFirst x c a b τ υ = 0 :=
  curvature_bianchi_row x hx a b c τ υ

example (x : R4) (hx : x ≠ 0) (μ j l k : Fin 4) :
    curvatureKernel μ j l k x =
      4 * κ / (oldRadius x : ℂ) ^ 4 *
        (mirror (oldNormal x) μ l * mirror (oldNormal x) j k -
          mirror (oldNormal x) μ k * mirror (oldNormal x) j l) :=
  curvature_mirror x hx μ j l k

example (x : R4) (hx : x ≠ 0) (μ α β : Fin 4) :
    spinorFirst x μ α β =
      (κ / (oldRadius x : ℂ) ^ 4) *
        (gradient (oldNormal x) μ * chargeSpin) α β :=
  spinor_gradient x hx μ α β

example (n : Four) (l : Fin 4) :
    angularTPhysical n l = wickCurrent n l :=
  angularT_eq_wick n l

/-! ## 6. `TargetFreeFlux.ActualFreeTKernel432` -/

example (x : R4) (hx : x ≠ 0) (l α β : Fin 4) :
    (∑ μ : Fin 4, partialDeriv μ (fun y => oldTkernel y μ l α β) x) = oldTdiv x l α β :=
  oldTdiv_derivative x hx l α β

example (x : R4) (hx : x ≠ 0) (l α β : Fin 4) :
    oldTdiv x l α β =
      3 * ∑ μ : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        curvatureKernel μ j l k x * gammaSpin j α a *
          spinorFirst x μ a b * gammaSpin k β b :=
  oldTdiv_spinor_only x hx l α β

example (x : R4) (hx : x ≠ 0) (l α β : Fin 4) :
    oldTdiv x l α β =
      ((12 * κ ^ 2 / (oldRadius x : ℂ) ^ 8) • wickCurrent (oldNormal x) l) α β :=
  oldTdiv_wick x hx l α β

example (x y : E4) (μ l α β : Fin 4) :
    pointRaw (![x, y]) (![rawT μ α, rawT l β]) =
      oldTkernel (oldCoords (x - y)) μ l α β :=
  actual_free_T_point x y μ l α β

/-! ## 7. `TargetFreeFlux.ActualFreeZRegistration432` -/

example (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (zWord μ) =
      ∫ xy : E4 × E4, profile [μ] F.pair.g xy.1 * F.pair.gp xy.2 *
        physicalPairKernel (xy.1 - xy.2) :=
  freeZ_word_product F μ

example (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (zWord μ) =
      -(∫ x, deriv (fun t => physicalPairKernel (line x (μ + 1) t)) 0 ∂F.pair.separation.law) :=
  freeZ_word_difference F μ

example (F : ActualFreeCalibration) : F.readings.Z = F.reference.Z :=
  actual_free_Z F

/-! ## 8. `TargetFreeFlux.ActualFreeTRegistration432` -/

example (x : E4) (hx : x ≠ 0) :
    (∑ μ : Fin 4, fderiv ℝ (physicalTKernel μ) x (EuclideanSpace.single (μ + 1) 1)) =
      (((12 * (1 / Real.pi ^ 2) * (1 / Real.pi ^ 2) / ‖x‖ ^ 8 : ℝ) : ℂ) •
        wickCurrent (normal x) 3) 0 3 :=
  physicalT_divergence x hx

example (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (divergenceWord .T μ) =
      -(∫ x, fderiv ℝ (physicalTKernel μ) x (EuclideanSpace.single (μ + 1) 1)
        ∂F.pair.separation.law) :=
  freeT_word_derivative F μ

example (F : ActualFreeCalibration) : F.readings.T = F.reference.T :=
  actual_free_T F

/-! ## 9. `TargetFreeFlux.ActualFreeSConservation432` -/

example (x : R4) (hx : x ≠ 0) (q : LowPlane) :
    Sfirst (curvDerivativeColumn x q) * Matrix.of (fun a b => spinorKernel a b x) +
      Ssecond (curvColumn x q) (fun μ => Matrix.of (fun a b => spinorFirst x μ a b)) = 0 :=
  S_pair_column_zero x hx q

example (x : R4) (hx : x ≠ 0) (l α β : Fin 4) : oldSTdiv x l α β = 0 :=
  oldSTdiv_zero x hx l α β

example (x : E4) (hx : x ≠ 0) :
    (∑ μ : Fin 4, fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ + 1) 1)) = 0 :=
  physicalS_divergence x hx

example (F : ActualFreeCalibration) : F.readings.S = 0 :=
  actual_free_S F

/-! ## 10. `TargetFreeFlux.ActualFreeLocalFlux432` -/

example (f : Test) (K : Fin 4 → E4 → ℂ)
    (hf : HasCompactSupport f) (s : Set E4) (hs : IsOpen s)
    (hfs : tsupport f ⊆ s) (hK : ∀ μ, ContDiffOn ℝ ∞ (K μ) s)
    (hdiv : ∀ x ∈ s, (∑ μ, fderiv ℝ (K μ) x (EuclideanSpace.single (μ + 1) 1)) = 0) :
    localFlux f K = 0 :=
  localFlux_zero f K hf s hs hfs hK hdiv

example (f g : Test) (K : Fin 4 → E4 → ℂ)
    (hf : ∀ μ, Integrable (fun x => profile [μ] f x * K μ x))
    (hg : ∀ μ, Integrable (fun x => profile [μ] g x * K μ x)) :
    localFlux (f - g) K = localFlux f K - localFlux g K :=
  localFlux_sub f g K hf hg

example (f g : Test) (K : Fin 4 → E4 → ℂ)
    (hf : ∀ μ, Integrable (fun x => profile [μ] f x * K μ x))
    (hg : ∀ μ, Integrable (fun x => profile [μ] g x * K μ x))
    (hfg : HasCompactSupport (f - g)) (s : Set E4) (hs : IsOpen s)
    (hfs : tsupport (f - g) ⊆ s) (hK : ∀ μ, ContDiffOn ℝ ∞ (K μ) s)
    (hdiv : ∀ x ∈ s, (∑ μ, fderiv ℝ (K μ) x (EuclideanSpace.single (μ + 1) 1)) = 0) :
    localFlux f K = localFlux g K :=
  localFlux_cutoff_independent f g K hf hg hfg s hs hfs hK hdiv

end FreeFluxClient
