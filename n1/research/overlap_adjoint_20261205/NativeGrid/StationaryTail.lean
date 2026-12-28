import NativeSmall

/-!
# A common quadratic bound for all winding terms
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

variable {n : ℕ} [NeZero n] {a A B C : ℝ}

theorem winding_square (ha : 0 < a) :
    Real.exp (-a*n) ≤ (4/a^2)*(n:ℝ)⁻¹^2 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h : a*n/2 ≤ Real.exp (a*n/2) := by linarith only [Real.add_one_le_exp (a*n/2)]
  have p : (a*n/2)^2 ≤ Real.exp (a*n) := by
    have b := pow_le_pow_left₀ (by positivity : 0 ≤ a*n/2) h 2
    rwa [sq (Real.exp _),←Real.exp_add,add_halves] at b
  rw [neg_mul,Real.exp_neg]
  have e := one_div_le_one_div_of_le (by positivity : 0 < (a*n/2)^2) p
  rw [one_div] at e
  exact e.trans_eq (by field_simp; ring)

def rowPrice (A B C a : ℝ) := A*(C+B^2*(4/a^2))

theorem rowPrice_nonneg (hA : 0 ≤ A) (hC : 0 ≤ C) : 0 ≤ rowPrice A B C a := by
  unfold rowPrice
  positivity

theorem row_uniform (hA : 0 ≤ A) (ha : 0 < a) :
    A*(C*(n:ℝ)⁻¹^2+B^2*Real.exp (-a*n)) ≤ rowPrice A B C a*(n:ℝ)⁻¹^2 := by
  have h := mul_le_mul_of_nonneg_left (winding_square (n:=n) ha) (sq_nonneg B)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left h (C*(n:ℝ)⁻¹^2)) hA).trans_eq ?_
  unfold rowPrice
  ring

theorem input_small (h : 2*C ≤ n) : C*(n:ℝ)⁻¹^2 ≤ 1 := by
  exact (scale_half _ h).trans (by norm_num)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.winding_square
#print axioms XuGap.MagneticGrid.rowPrice_nonneg
#print axioms XuGap.MagneticGrid.row_uniform
#print axioms XuGap.MagneticGrid.input_small
