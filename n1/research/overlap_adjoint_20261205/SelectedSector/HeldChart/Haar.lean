import HeldChart.Calibration

/-! Recover the absolute Haar density from a calibration set. Its overall coefficient is forced by the original probability measure. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

theorem coefficient :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Set (Fin 3 → ℝ), (∀ x ∈ s, admissible x) → MeasurableSet s →
      gaugeHaar (link '' s) = ENNReal.ofReal c * weight s := by
  obtain ⟨t,q,ht,pos,fin,h⟩ := calibration
  have n := ENNReal.div_ne_top (measure_ne_top gaugeHaar (link '' t)) pos.ne'
  refine ⟨(gaugeHaar (link '' t) / weight t).toReal,
    ENNReal.toReal_pos (ENNReal.div_pos h.ne' fin).ne' n,?_⟩
  intro s p hs
  rw [ENNReal.ofReal_toReal n,← ENNReal.mul_div_right_comm,mul_comm (gaugeHaar (link '' t)),
    normalized p q hs ht,mul_comm (weight t)]
  exact (ENNReal.mul_div_cancel_right pos.ne' fin).symm

def density (x : Fin 3 → ℝ) := coefficient.choose * jac x

theorem smooth_density : ContDiff ℝ ∞ density := contDiff_const.mul jac_smooth

theorem at_zero : density 0 = coefficient.choose := by rw [density,jac_one,mul_one]

theorem lower (x : Fin 3 → ℝ) : density 0 / 2 < density x := by
  rw [at_zero,density,div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left (jac_lower _) coefficient.choose_spec.1

theorem density_pos (x : Fin 3 → ℝ) : 0 < density x :=
  mul_pos coefficient.choose_spec.1 (jac_positive _)

theorem density_ratio {x : Fin 3 → ℝ} {V : SU2} (p : protectedPair x V) :
    (fderiv ℝ (translation V) x).det = density x / density (translation V x) := by
  rw [determinant_ratio p,density,density,mul_div_mul_left _ _ coefficient.choose_spec.1.ne']

theorem haar_image {s : Set (Fin 3 → ℝ)}
    (p : ∀ x ∈ s, admissible x) (hs : MeasurableSet s) :
    gaugeHaar (link '' s) = ∫⁻ x in s, ENNReal.ofReal (density x) := by
  rw [coefficient.choose_spec.2 s p hs]
  simp_rw [density,ENNReal.ofReal_mul coefficient.choose_spec.1.le]
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.coefficient
#print axioms XuGap.HeldChart.density
#print axioms XuGap.HeldChart.smooth_density
#print axioms XuGap.HeldChart.at_zero
#print axioms XuGap.HeldChart.lower
#print axioms XuGap.HeldChart.density_pos
#print axioms XuGap.HeldChart.density_ratio
#print axioms XuGap.HeldChart.haar_image
