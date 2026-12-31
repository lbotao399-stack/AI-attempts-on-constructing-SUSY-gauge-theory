import ChargeCalibration.Calibration
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ChargeCalibration

abbrev Plane := EuclideanSpace ℂ (Fin 2)
abbrev Transfer := Plane →L[ℂ] Plane

noncomputable def vector (w : Direction) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm ![w.σ, w.τ]

noncomputable def column (p : Frame) (w : Direction) := p.Λ • vector w
noncomputable def size (p : Frame) := p.Λ^2 / p.r

theorem vector_unit (w : Direction) : ‖vector w‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖w.σ‖^2 + ‖w.τ‖^2) = 1
  rw [w.unit, Real.sqrt_one]

theorem column_norm (p : Frame) (w : Direction) : ‖column p w‖ = p.Λ := by
  rw [column, norm_smul, vector_unit, Real.norm_eq_abs, abs_of_pos p.hΛ, mul_one]

theorem size_pos (p : Frame) : 0 < size p := div_pos (pow_pos p.hΛ _) p.hr

/-- B is the dimensionless step L^(7/2) M. The column identity is the
original lift, read backwards. No product commutations are needed. -/
theorem one_step {L : ℝ} (hL : 0 < L) {p r : Frame} {u w : Direction} {B : Transfer}
    (ha : p.r = L * r.r)
    (hc : column p u = Real.sqrt L • B (column r w)) :
    size p ≤ ‖B‖^2 * size r := by
  have h : p.Λ ≤ Real.sqrt L * (‖B‖ * r.Λ) := by
    rw [← column_norm p u, hc, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← column_norm r w]
    exact mul_le_mul_of_nonneg_left (B.le_opNorm _) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ p.hΛ.le h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hL.le] at hsq
  unfold size
  rw [ha, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hL r.hr) r.hr]
  apply (mul_le_mul_of_nonneg_right hsq r.hr.le).trans
  exact le_of_eq (by ring)

end ChargeCalibration

#print axioms ChargeCalibration.vector_unit
#print axioms ChargeCalibration.column_norm
#print axioms ChargeCalibration.size_pos
#print axioms ChargeCalibration.one_step
