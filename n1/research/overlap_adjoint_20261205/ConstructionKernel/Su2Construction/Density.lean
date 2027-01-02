import Su2Construction.Convolution
import Su2Construction.Haar

/-! The gauge term of the integrated identity is the full product derivative.
The collar is never replaced by a hard restriction of the integration domain. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (β : ℝ) (U : Config n)

theorem hit_face (x : Site n) (μ ν : Fin 4) :
    HasDerivAt (fun t => faceWeight β (R.flow.move t U) x μ ν)
      (faceHit R β U x μ ν) 0 := by
  by_cases h : μ < ν
  · simp only [faceWeight,faceHit,if_pos h]
    exact hit_weight R _ (fun V => along_plaquette R V x μ ν) U β
  · simp only [faceWeight,faceHit,if_neg h]
    exact hasDerivAt_const _ _

theorem hit_density :
    HasDerivAt (fun t => gaugeDensity β (R.flow.move t U)) (densityHit R β U) 0 := by
  have hν (x : Site n) (μ : Fin 4) :=
    hit_prod (p := fun t => faceWeight β (R.flow.move t U) x μ)
      (q := faceHit R β U x μ) (hit_face R β U x μ)
  have hμ (x : Site n) :=
    hit_prod (p := fun t μ => ∏ ν, faceWeight β (R.flow.move t U) x μ ν)
      (q := fun μ => productHit (faceWeight β (R.flow.move 0 U) x μ) (faceHit R β U x μ))
      (hν x)
  have hx := hit_prod (p := fun t x => ∏ μ, ∏ ν, faceWeight β (R.flow.move t U) x μ ν)
      (q := fun x => productHit (fun μ => ∏ ν, faceWeight β (R.flow.move 0 U) x μ ν)
        (fun μ => productHit (faceWeight β (R.flow.move 0 U) x μ) (faceHit R β U x μ))) hμ
  simp only [R.flow.zero] at hx
  exact hx

theorem full_gauge_hit :
    velocity R.flow (gaugeFactor β) U = (densityHit R β U : ℂ) ∧
    (gaugeDensity β U = 0 → densityHit R β U = 0) := by
  have h : velocity R.flow (gaugeFactor β) U = (densityHit R β U : ℂ) :=
    (hit_density R β U).ofReal_comp.deriv
  refine ⟨h,fun hz => Complex.ofReal_eq_zero.mp ?_⟩
  rw [← h, factor_zero R β U hz]

theorem mass_hit (m : ℝ) (h : ‖slack (wilsonH U)‖ < 1) :
    matrixHit R m U = (charge : Op n) * (((1-m:ℝ):ℂ) •
      Matrix.of (fun i j : Slot n => velocity R.flow (fun V => overlap V i j) U)) := by
  ext i j
  apply HasDerivAt.deriv
  simp only [majoranaMatrix,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  apply HasDerivAt.sum
  intro l _
  apply HasDerivAt.const_mul
  simp only [massive, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (((along_dirac R U h).entry l j).at_zero.const_mul _).const_add _

end XuGap.Su2Construction
end
