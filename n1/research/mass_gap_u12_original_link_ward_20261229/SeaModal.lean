import XuGap.SeaPositive

/-!
# Exact evolved squared length at a repeated level

The relation is multiplied through by the squared height. Neither
the kernel nor the top level requires a separate convention.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (U : Config n) {β m : ℝ} (ha : gaugeDensity β U ≠ 0)
    (H : Heights (square U)) (hm : 0 < m) (u : Slot n → ℂ)

include ha hm

theorem modal_gram (x : ℝ) :
    (green U m * H.P x) * star (green U m * H.P x) =
      star (green U m) * green U m * H.P x := by
  rw [normal_green U ha hm,star_mul,H.adjoint,← mul_assoc,
    mul_assoc (green U m) (H.P x),(H.fibre x).idempotent]
  have e := congrArg star (fibre_green U ha H hm x)
  rw [star_mul,star_mul,H.adjoint] at e
  rw [mul_assoc,← e,mul_assoc]

theorem modal_cost {x : ℝ} (hx : x ∈ H.points) :
    (height m x * len ((u ᵥ* green U m) ᵥ* H.P x))^2 =
      (1-x) * (len (u ᵥ* H.P x))^2 := by
  have h := green_level U ha H hm hx
  rw [← Complex.ofReal_one,← Complex.ofReal_sub] at h
  apply Complex.ofReal_injective
  rw [mul_pow,Complex.ofReal_mul,Complex.ofReal_mul,Matrix.vecMul_vecMul,
    len_row,len_row,H.adjoint,(H.fibre x).idempotent,modal_gram U ha H hm,
    ← eval_scale,← eval_scale,h]

theorem modal_le (hb : m ≤ 1) {x : ℝ} (hx : x ∈ H.points) :
    (m * len ((u ᵥ* green U m) ᵥ* H.P x))^2 ≤ (len (u ᵥ* H.P x))^2 := by
  obtain ⟨h0,h1⟩ := H.range x hx
  have ht := (height_bounds h0 h1 hm.le hb).1
  apply le_trans (pow_le_pow_left₀ (mul_nonneg hm.le (len_nonneg _))
    (mul_le_mul_of_nonneg_right ht (len_nonneg _)) 2)
  rw [modal_cost U ha H hm u hx]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ h0) (sq_nonneg _)).trans_eq (one_mul _)

include H

theorem evolved_le (hb : m ≤ 1) :
    len (u ᵥ* green U m) ≤ len u / m := by
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm]
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [mul_pow,← ends_sum U H (u ᵥ* green U m),← ends_sum U H u,Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => by rw [← mul_pow]; exact modal_le U ha H hm u hb hx

#print axioms XuGap.Measured.Sea.modal_gram
#print axioms XuGap.Measured.Sea.modal_cost
#print axioms XuGap.Measured.Sea.modal_le
#print axioms XuGap.Measured.Sea.evolved_le

end XuGap.Measured.Sea
