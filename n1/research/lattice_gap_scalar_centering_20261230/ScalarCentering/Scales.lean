import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

namespace ScalarCentering

/-- A real power per level, with a natural level index. -/
noncomputable def pace (L p : ℝ) (t : ℕ) := (L ^ p) ^ t

noncomputable def mesh (L h : ℝ) (t : ℕ) := h * pace L (-1) t
noncomputable def resolution (L : ℝ) (t : ℕ) := pace L (-9 / 10) t
noncomputable def price (L C ε : ℝ) (t : ℕ) := C * pace L (-1 + ε) t

variable {L h C ε γ : ℝ}

theorem pace_pos (hL : 0 < L) (p : ℝ) (t : ℕ) : 0 < pace L p t :=
  pow_pos (Real.rpow_pos_of_pos hL p) t

theorem pace_mul (hL : 0 < L) (x y : ℝ) (t : ℕ) :
    pace L x t * pace L y t = pace L (x + y) t := by
  rw [pace, pace, pace, Real.rpow_add hL, mul_pow]

theorem mesh_formula (L h : ℝ) (t : ℕ) : mesh L h t = h / L ^ t := by
  rw [mesh, pace, Real.rpow_neg_one, inv_pow, div_eq_mul_inv]

theorem mesh_hierarchy (hL : 1 < L) (hh : 0 < h) (h₁ : h ≤ 1) (t : ℕ) :
    0 < mesh L h t ∧ mesh L h t ≤ resolution L t ∧ resolution L t ≤ 1 := by
  have hL0 : 0 < L := by linarith
  refine ⟨mul_pos hh (pace_pos hL0 _ _), ?_, ?_⟩
  · calc
      mesh L h t ≤ 1 * pace L (-1) t :=
        mul_le_mul_of_nonneg_right h₁ (pace_pos hL0 _ _).le
      _ ≤ resolution L t := by
        rw [one_mul]
        exact pow_le_pow_left₀ (by positivity : 0 ≤ L ^ (-1 : ℝ))
          (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)) t
  · exact pow_le_one₀ (by positivity : 0 ≤ L ^ (-9 / 10 : ℝ))
      (Real.rpow_lt_one_of_one_lt_of_neg hL (by norm_num)).le

theorem mesh_power (hL : 0 < L) (hh : 0 ≤ h) (γ : ℝ) (t : ℕ) :
    mesh L h t ^ γ = h ^ γ * pace L (-γ) t := by
  rw [mesh_formula, div_eq_mul_inv, Real.mul_rpow hh (by positivity), Real.inv_rpow
    (by positivity), ← Real.rpow_natCast_mul hL.le, mul_comm (t : ℝ),
    Real.rpow_mul_natCast hL.le, ← inv_pow, ← Real.rpow_neg hL.le]
  rfl

theorem price_nonneg (hL : 0 < L) (hC : 0 ≤ C) (ε : ℝ) (t : ℕ) :
    0 ≤ price L C ε t := mul_nonneg hC (pace_pos hL _ _).le

theorem cost_exponent (hL : 0 < L) (ε γ : ℝ) (t : ℕ) :
    pace L (-1 + ε) t * pace L (-γ) t * resolution L t =
      pace L (1/10 + ε - γ) t * (pace L (-1) t)^2 := by
  rw [resolution, pow_two, pace_mul hL, pace_mul hL, pace_mul hL, pace_mul hL]
  ring_nf

end ScalarCentering

#print axioms ScalarCentering.pace_pos
#print axioms ScalarCentering.pace_mul
#print axioms ScalarCentering.mesh_formula
#print axioms ScalarCentering.mesh_hierarchy
#print axioms ScalarCentering.mesh_power
#print axioms ScalarCentering.price_nonneg
#print axioms ScalarCentering.cost_exponent
