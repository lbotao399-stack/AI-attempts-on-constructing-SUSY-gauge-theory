import SeedAnnulus.Subtraction

/-! Use the flat row on the whole extended vector and require the nonlinear input remainder only on the actual transported stencil. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open Matrix
open scoped Matrix
variable {I J : Type} [Fintype I] [Fintype J]
    {L u ε t : ℝ} {P Q : Matrix I J ℝ} {j : J}

structure Transport (P Q : Matrix I J ℝ) (j : J) (L u ε : ℝ) : Prop where
  column : ∑ i, |P i j| ≤ L
  change : ∑ i, |P i j-Q i j| ≤ L*(u+ε)
  flat : ∀ i, ∑ k, |Q i k| ≤ L
  touched : ∀ i, P i j ≠ 0 → ∑ k, |P i k-Q i k| ≤ L*(u+ε)

theorem row_action {a z : I → ℝ} {A B : ℝ} (ha : ∑ i, |a i| ≤ A)
    (hB : 0 ≤ B) (hz : ∀ i, a i ≠ 0 → |z i| ≤ B) :
    |a ⬝ᵥ z| ≤ A*B := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hB)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : a i = 0
  · simp [h]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz i h) (abs_nonneg _)

theorem perturb (T : Transport P Q j L u ε) {x y : I → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, P i j ≠ 0 → |x i-y i| ≤ a) (k : ∀ i, |y i| ≤ b) :
    |(Pᵀ *ᵥ x) j - (Qᵀ *ᵥ y) j| ≤ L*a + L*(u+ε)*b := by
  have h₁ := row_action (a := fun i => P i j) (z := x-y) T.column ha h
  have h₂ := row_action (a := fun i => P i j-Q i j) (z := y) T.change hb (fun i _ => k i)
  have e : (Pᵀ *ᵥ x) j - (Qᵀ *ᵥ y) j =
      (fun i => P i j) ⬝ᵥ (x-y) + (fun i => P i j-Q i j) ⬝ᵥ y := by
    simp only [mulVec,dotProduct,transpose_apply,Pi.sub_apply,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.Transport
#print axioms XuGap.SeedAnnulus.row_action
#print axioms XuGap.SeedAnnulus.perturb
