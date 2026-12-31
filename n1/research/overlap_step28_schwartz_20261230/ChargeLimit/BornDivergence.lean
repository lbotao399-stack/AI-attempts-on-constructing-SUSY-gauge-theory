import ChargeLimit.BornAxial

/-! Pointwise free divergence for arbitrary nonzero separation.
The displayed columns are divided by their common factor four. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}

lemma right_sum (x : Space) (h : k ≠ l) :
    ∑ μ, dRight (gamma k * gamma l) μ x =
      (-8 * rad 5 x) • Q (gamma k * gamma l) x := by
  simp only [dRight,Finset.sum_add_distrib]
  rw [← Finset.smul_sum,sandwich_sum h,smul_zero,zero_add,weighted,weighted_right,Q]

theorem first_sum (hx : x ≠ 0) (h : k ≠ l) :
    ∑ μ, dFirst (gamma k * gamma l) μ x = 0 := by
  simp only [dFirst,Finset.sum_sub_distrib,← Finset.smul_sum]
  rw [axial_sum hx,right_sum x h,smul_smul,← mul_assoc]
  norm_num

theorem second_sum (hx : x ≠ 0) (M : Mat) :
    ∑ μ, dSecond M μ x = (-4 * rad 4 x) • M := by
  simp only [dSecond,square,Matrix.one_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin]
  rw [weighted,weighted_left,slash_square,Matrix.smul_mul,Matrix.one_mul,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_smul,← add_smul]
  congr 1
  rw [mul_assoc (-8:ℂ),mul_comm (rad 5 x),rad_step hx 4]
  push_cast
  ring

end ChargeLimit.Born
