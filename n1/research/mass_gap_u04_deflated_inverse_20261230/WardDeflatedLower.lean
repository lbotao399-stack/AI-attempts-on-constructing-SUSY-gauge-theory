import XuGap.WardDeflatedUpper

/-!
# The converse for any lower bound on all k-slot remainders
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

omit [Fintype I] [DecidableEq I] in
theorem multiply_layer (hx : ∀ i, 0 ≤ x i) (u : Finset I) (k : ℕ) :
    action k u (item x u) + action (k+1) u (item x u * (u.card:ℝ)) ≤
      action (k+1) u (item x u) * ((k:ℝ)+1) := by
  by_cases h : u.card ≤ k
  · have g : u.card ≤ k+1 := by omega
    simp only [action,if_pos h,if_pos g]
    have hr : (u.card:ℝ) ≤ k := by exact_mod_cast h
    rw [mul_add,mul_one,add_comm]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hr (item_nn _ hx _)) _
  by_cases g : u.card ≤ k+1
  · have he : u.card = k+1 := by omega
    simp [action,he]
  simp [action,h,g]

theorem lower_step (hx : ∀ i, 0 ≤ x i) (k : ℕ) {b : ℝ}
    (hb : ∀ u : Finset I, u.card ≤ k → b ≤ 1 + ∑ i ∈ uᶜ, x i) :
    totalThrough x k * b ≤ totalThrough x (k+1) * ((k:ℝ)+1) := by
  calc
    _ ≤ ∑ u : Finset I, action k u (item x u * (1 + ∑ i ∈ uᶜ, x i * (1-(0:ℝ)))) := by
      rw [totalThrough,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro u _
      by_cases h : u.card ≤ k
      · simp only [action,if_pos h,sub_zero,mul_one]
        exact mul_le_mul_of_nonneg_left (hb u h) (item_nn x hx u)
      simp [action,h]
    _ ≤ _ := by
      rw [degree_identity x (fun _ => 0),totalThrough,totalThrough,← Finset.sum_add_distrib,
        Finset.sum_mul]
      simp only [sub_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
      apply Finset.sum_le_sum
      exact fun u _ => multiply_layer x hx u k

#print axioms XuGap.WardDeflated.multiply_layer
#print axioms XuGap.WardDeflated.lower_step

end XuGap.WardDeflated
