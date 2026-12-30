import Recon.Proof.Rotations
import Recon.Stmt.Poincare

/-! # The node `AxisTurn`: a rotation turns each axis to the third one -/

noncomputable section

open scoped ComplexConjugate
open Complex Matrix GoT LatticeGap

namespace Recon.Axis

/-- The number `1/√2`. -/
def s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem s_sq : s * s = 1 / 2 := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [s, ← Complex.ofReal_mul, h]; norm_num

theorem s_conj : conj s = s := Complex.conj_ofReal _

/-- It turns the third axis to the first one. -/
def u0 : SL2 := ⟨!![s, -s; s, s], by rw [Matrix.det_fin_two_of]; linear_combination 2 * s_sq⟩

/-- It turns the third axis to the second one. -/
def u1 : SL2 := ⟨!![s, I * s; I * s, s], by rw [Matrix.det_fin_two_of]; linear_combination 2 * s_sq - s * s * I_mul_I⟩

theorem _root_.Recon.axisTurn : AxisTurn := by
  intro k
  fin_cases k
  · refine ⟨u0, Matrix.mem_unitaryGroup_iff.mpr ?_, fun z => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [u0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, s_conj] <;>
        first | ring1 | linear_combination 2 * s_sq
    · rw [Matrix.SpecialLinearGroup.coe_inv, Fin.zero_eta, Plane.boost0, Plane.boost2]
      generalize Complex.cosh (z / 2) = p
      generalize Complex.sinh (z / 2) = q
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u0, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination -2 * p * s_sq | linear_combination -2 * q * s_sq
  · refine ⟨u1, Matrix.mem_unitaryGroup_iff.mpr ?_, fun z => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [u1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, s_conj] <;>
        first | ring1 | linear_combination 2 * s_sq - s * s * I_mul_I
    · rw [Matrix.SpecialLinearGroup.coe_inv, Fin.mk_one, Plane.boost1, Plane.boost2]
      generalize Complex.cosh (z / 2) = p
      generalize Complex.sinh (z / 2) = q
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u1, Matrix.adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination -2 * p * s_sq + (p - q) * (s * s) * I_mul_I
      · linear_combination 2 * I * q * s_sq
      · linear_combination -2 * I * q * s_sq
      · linear_combination -2 * p * s_sq + (p + q) * (s * s) * I_mul_I
  · exact ⟨1, one_mem _, fun z => by simp⟩

example : AxisTurn := axisTurn

end Recon.Axis
