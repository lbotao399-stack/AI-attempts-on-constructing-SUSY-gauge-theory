import Recon.Stmt.Fixed

/-! # The node `BoostNormal`: the boosts along one axis generate `SL(2, ℂ)` as a normal subgroup

The commutators of a boost with the unipotent matrices are all unipotent matrices, and these generate the group. -/

noncomputable section

open Complex Matrix GoT

namespace Recon.BoostN

def nu (z : ℂ) : SL2 := ⟨!![1, z; 0, 1], by simp⟩

def nl (z : ℂ) : SL2 := ⟨!![1, 0; z, 1], by simp⟩

theorem half : ∃ r r' : ℂ, r ^ 2 = 2 ∧ r * r' = 1 ∧ (Fixed.bz (Real.log 2 : ℝ)).1 = !![r, 0; 0, r'] := by
  refine ⟨cexp ((Real.log 2 : ℝ) / 2), cexp (-((Real.log 2 : ℝ) / 2)), ?_, ?_, rfl⟩
  · rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((Real.log 2 : ℝ) / 2) = (Real.log 2 : ℝ) by push_cast; ring, ← Complex.ofReal_exp,
      Real.exp_log two_pos]; simp
  · rw [← Complex.exp_add]; simp

/-- A commutator lies in a normal subgroup. -/
theorem comm_mem {N : Subgroup SL2} (hN : N.Normal) {b : SL2} (hb : b ∈ N) (g : SL2) : b * (g * b⁻¹ * g⁻¹) ∈ N :=
  N.mul_mem hb (hN.conj_mem _ (N.inv_mem hb) g)

end Recon.BoostN

namespace Recon.Fixed

open BoostN

/-- **The node `BoostNormal`.** -/
theorem boostNormal : BoostNormal := by
  intro N hN hb
  obtain ⟨r, r', r2, rr, e⟩ := half
  have hu (z : ℂ) : nu z ∈ N := by
    convert comm_mem hN (hb (Real.log 2)) (nu z) using 1
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, e, nu, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -rr
    · linear_combination z * rr - z * r2
    · linear_combination -rr
  have hl (z : ℂ) : nl z ∈ N := by
    convert comm_mem hN (hb (Real.log 2)) (nl (-2 * z)) using 1
    have r3 : r' ^ 2 * 2 = 1 := by linear_combination (r * r' + 1) * rr - r' ^ 2 * r2
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, e, nl, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -rr
    · linear_combination z * r3 - 2 * z * rr
    · linear_combination -rr
  have main (A : SL2) (h : A.1 1 0 ≠ 0) : A ∈ N := by
    have d := A.2
    rw [Matrix.det_fin_two] at d
    have : A = nu ((A.1 0 0 - 1) / A.1 1 0) * nl (A.1 1 0) * nu ((A.1 1 1 - 1) / A.1 1 0) := by
      apply Subtype.ext
      simp only [Matrix.SpecialLinearGroup.coe_mul, nu, nl, Matrix.mul_fin_two]
      rw [Matrix.eta_fin_two A.1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> first | ring1 | linear_combination -d | linear_combination d
    rw [this]
    exact N.mul_mem (N.mul_mem (hu _) (hl _)) (hu _)
  refine (Subgroup.eq_top_iff' N).2 fun A => ?_
  by_cases h : A.1 1 0 = 0
  · have d := A.2
    rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at d
    refine (N.mul_mem_cancel_right (hl 1)).1 (main _ ?_)
    simpa [nl, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h] using right_ne_zero_of_mul_eq_one d
  · exact main A h

end Recon.Fixed
