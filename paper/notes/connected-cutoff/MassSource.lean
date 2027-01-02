import MassComplex
import MassVacuum
import MassAdditive

/-! # Reading complex masses as actual integrated Pfaffians

The interpolation variable couples to I-D. An additive pair source is a
different variable and entails the degree factor in additive_vacuum.
-/
namespace Paper.Occupied
open MeasureTheory
noncomputable section
variable {N : ℕ+} (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem massVacuum_complex (z : ℂ) :
    (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z =
      ∫ U, pfaffian (pairs N) (onSpin chargeConj *
        (z • (1 : FieldOp N) + (1-z) • overlap cut (fermionLinks U))) /
          pfaffian (pairs N) (onSpin chargeConj) ∂μ := by
  rw [massVacuum_integral cut h]
  exact integral_congr_ae (h.mono fun _ hu => massPoly_eval_complex cut _ hu z)

theorem additive_vacuum {z : ℂ} (hz : 1+z ≠ 0) :
    (∫ U, gluinoIntegral cut (fermionLinks U) 0 (z • onSpin chargeConj) ∂μ) =
      (1+z)^(6*N.val^4) * (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) (z/(1+z)) := by
  rw [massVacuum_integral cut h,← integral_const_mul]
  exact integral_congr_ae (h.mono fun _ hu => gluino_source_complex cut _ hu hz)

theorem massVacuum_source {w : ℂ} (hw : 1-w ≠ 0) :
    (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) w =
      (1-w)^(6*N.val^4) *
        ∫ U, gluinoIntegral cut (fermionLinks U) 0 ((w/(1-w)) • onSpin chargeConj) ∂μ := by
  have he : 1 + w/(1-w) = (1-w)⁻¹ := by field_simp; ring
  have hn : 1 + w/(1-w) ≠ 0 := he ▸ inv_ne_zero hw
  rw [additive_vacuum cut h hn,he,div_inv_eq_mul,div_mul_cancel₀ w hw,← mul_assoc,
    ← mul_pow,mul_inv_cancel₀ hw,one_pow,one_mul]

/-- A nonvanishing exponential allows arbitrary scalar counterterms.
Only a strict unit bound for the residual is used. -/
theorem massVacuum_disk_of_residual (b : ℂ → ℂ) {r : ℝ}
    (he : ∀ z : ℂ, ‖z‖ < r →
      ‖Complex.exp (-b z) * (∫ U, pfaffian (pairs N) (onSpin chargeConj *
        (z • (1 : FieldOp N) + (1-z) • overlap cut (fermionLinks U))) /
          pfaffian (pairs N) (onSpin chargeConj) ∂μ) / (massPartition cut μ 0 : ℂ) - 1‖ < 1) :
    ∀ z : ℂ, ‖z‖ < r → (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0 := by
  intro z hz hzero
  have hi := he z hz
  rw [← massVacuum_complex cut h,hzero,mul_zero,zero_div,zero_sub,norm_neg,norm_one] at hi
  exact lt_irrefl _ hi

end
end Paper.Occupied
