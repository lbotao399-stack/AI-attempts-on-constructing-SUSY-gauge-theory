import ChargeCalibration.WickCurrent
import ChargeCalibration.Smear

namespace ChargeCalibration
open GoT MeasureTheory

/-- Move time back to index 3 in the U01 Clifford calculation. -/
noncomputable def normal (x : E4) : Four := fun j => ↑(x (j+1) / ‖x‖)

theorem normal_unit {x : E4} (hx : x ≠ 0) : ∑ j, (normal x j)^2 = 1 := by
  have hs : ‖x‖^2 = ∑ j, (x (j+1))^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 4)) (fun j => x j ^ 2) |>.symm
  simp only [normal, ← Complex.ofReal_pow, div_pow, ← Complex.ofReal_sum, ← Finset.sum_div]
  rw [← hs, div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)), Complex.ofReal_one]

/-- Smearing the first T against a differentiated profile contributes
one minus sign. Only the upper-right Weyl entry is read. -/
noncomputable def testT (p : Separation) (κ κ' : ℝ) : ℂ :=
  -(∫ x, ((12 * κ * κ' / ‖x‖^8 : ℂ) • wickCurrent (normal x) 3) 0 3 ∂p.law)

theorem testT_eq (p : Separation) (κ κ' : ℝ) :
    testT p κ κ' = -((∫ x, 72 * κ * κ' / ‖x‖^8 ∂p.law : ℝ) : ℂ) := by
  rw [testT, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  filter_upwards [p.bounds] with x hx
  exact wick_current_entry (normal_unit (point_ne p.hg hx.1)) _ _ _

theorem testT_floor (p : Separation) {κ κ' : ℝ} (h : 0 < κ) (h' : 0 < κ') :
    p.law.real Set.univ * (72 * κ * κ' / p.radius^8) ≤ -(testT p κ κ').re := by
  letI := p.finite
  rw [testT_eq, Complex.neg_re, Complex.ofReal_re, neg_neg]
  have hi : Integrable (fun x : E4 => 72 * κ * κ' / ‖x‖^8) p.law :=
    off_origin p (continuousOn_const.div (continuous_norm.pow 8).continuousOn
      (fun _ hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
  rw [← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (integrable_const _) hi
  filter_upwards [p.bounds] with x hx
  exact div_le_div_of_nonneg_left (by positivity)
    (pow_pos (norm_pos_iff.mpr (point_ne p.hg hx.1)) _)
    (pow_le_pow_left₀ (norm_nonneg _) hx.2 _)

end ChargeCalibration

#print axioms ChargeCalibration.normal_unit
#print axioms ChargeCalibration.testT_eq
#print axioms ChargeCalibration.testT_floor
