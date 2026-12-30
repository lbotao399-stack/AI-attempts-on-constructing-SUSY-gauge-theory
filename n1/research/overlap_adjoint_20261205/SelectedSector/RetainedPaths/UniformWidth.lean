import RetainedPaths.CompleteCost

/-! At fixed cover exponent the weighted price per input slot costs the inverse cube of the square root of the blocking width. The long first-power row is allowed to grow as the width itself. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
variable {R s b h χ B : ℝ} {k : ℕ}

def widthCost (s b χ B : ℝ) :=
  (1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.exp χ * (Real.sqrt (1+b^2)*(1+s))) +
    Real.exp (2*χ)*(B+s)

theorem width_factor (p : 0 < R) (cap : R^3 ≤ h) (hs : 0 ≤ s) (hb : 0 ≤ B)
    (cut : R^2 * Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1) :
    slotBudget k (s/R^3) b h χ (B*R^2)/h ≤ widthCost s b χ B / R^3 := by
  have t := (one_le_div (pow_pos p 3)).mpr cap
  have e : Real.exp (-(1:ℝ)/4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have ge := sub_pos.mpr e
  have v := inv_pos.mpr ge
  have hh := (pow_pos p 3).trans_le cap
  have cheap : Real.exp (-((k+1:ℕ):ℝ)/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  rw [div_le_iff₀ hh,div_mul_eq_mul_div,mul_div_assoc]
  unfold widthCost slotBudget
  rw [add_mul,sub_eq_add_neg (2*χ),← neg_div,Real.exp_add]
  apply add_le_add
  · rw [mul_assoc,mul_assoc,mul_assoc,show h*(s/R^3)=s*(h/R^3) by ring]
    apply mul_le_mul_of_nonneg_left _ v.le
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [add_mul,one_mul]
    exact add_le_add t le_rfl
  · rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [mul_add,add_mul,mul_left_comm _ B,mul_comm _ (R^2),show h*(s/R^3)=s*(h/R^3) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (cut.trans t) hb)
      (mul_le_of_le_one_left (mul_nonneg hs (zero_le_one.trans t)) cheap)

theorem width_nonneg (p : 0 < R) (hs : 0 ≤ s) (hb : 0 ≤ B) (h : ℝ) (hh : 0 < h)
    (k : ℕ) (b χ : ℝ) :
    0 ≤ slotBudget k (s/R^3) b h χ (B*R^2) / h := by
  have e := sub_pos.mpr (show Real.exp (-(1:ℝ)/4) < 1 from Real.exp_lt_one_iff.mpr (by norm_num))
  unfold slotBudget
  positivity

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.widthCost
#print axioms XuGap.RetainedPaths.width_factor
#print axioms XuGap.RetainedPaths.width_nonneg
