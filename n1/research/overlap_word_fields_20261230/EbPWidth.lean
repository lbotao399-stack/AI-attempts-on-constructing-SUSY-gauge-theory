import EbPClaim
import EbYRate

/-! Scalar arithmetic for the slab and the two independent heat widths. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open SlabTransfer SlabCoefficients
namespace SlabDensity
variable {I : Type}

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem width_real (n : ℕ) : (width n : ℝ) = 1/2 * scale n := by simp [width,scale]

theorem width_le (n : ℕ) : (width n : ℝ) ≤ 1 := by
  rw [width_real]
  have h : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem split_inv (s : ℝ≥0) (i : ℕ) : (split s i : ℝ)⁻¹ = ((i:ℝ)+1) * (s:ℝ)⁻¹ := by
  simp [split,div_eq_mul_inv,mul_comm]

theorem power_cost (a : Pair I) (s h : ℝ≥0) (D : ℝ) (k J : ℕ) (i : Fin (J+1)) :
    cost (summand a s h (D * (s:ℝ)⁻¹ ^ k) (signed J i) i (J-i.val)) =
      (‖signed J i‖ * (((J-i.val : ℕ) : ℝ)+1)^(J-i.val) * ((i.val : ℝ)+1)^i.val) *
        (D * (s:ℝ)⁻¹ ^ (k+J)) := by
  simp only [cost,summand,split_inv,mul_pow]
  have e : (s:ℝ)⁻¹ ^ (k+J) =
      (s:ℝ)⁻¹ ^ k * ((s:ℝ)⁻¹ ^ (J-i.val) * (s:ℝ)⁻¹ ^ i.val) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
  rw [e]
  ring

theorem charge_pos (J : ℕ) : 0 ≤ charge J := by
  unfold charge
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)

theorem factor_pos (k J : ℕ) : 0 ≤ factor k J :=
  mul_nonneg (charge_pos _) (by positivity)

theorem convert_cost (n k J : ℕ) (D : ℝ) :
    charge J * (D * (width n : ℝ)⁻¹ ^ (k+J)) =
      factor k J * D * (scale n ^ (k+J))⁻¹ := by
  rw [width_real,mul_inv,show ((1:ℝ)/2)⁻¹ = 2 from by norm_num,mul_pow,inv_pow,factor]
  ring

#print axioms SlabDensity.width_pos
#print axioms SlabDensity.width_real
#print axioms SlabDensity.width_le
#print axioms SlabDensity.split_inv
#print axioms SlabDensity.power_cost
#print axioms SlabDensity.charge_pos
#print axioms SlabDensity.factor_pos
#print axioms SlabDensity.convert_cost
end SlabDensity
