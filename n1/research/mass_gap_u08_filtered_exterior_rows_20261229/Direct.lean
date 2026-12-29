import ExteriorRead.Heights

/-! Both rows have the same height list. The direct term is
diagonal, including any tie of the underlying eigenvalues. -/

namespace ExteriorRead
open Matrix
open scoped InnerProductSpace

variable {κ ι : Type} [Fintype κ] [Fintype ι] {R T : ℝ}

theorem lengths (P : Frame κ ι R) (Q : Frame κ ι T)
    (hr : 0 ≤ R) (ht : 0 ≤ T) :
    ∑ i, P.r i * Q.r i ≤ R*T := by
  apply le_of_sq_le_sq _ (mul_nonneg hr ht)
  rw [mul_pow]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ P.r Q.r).trans
  exact mul_le_mul P.budget Q.budget
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)

theorem direct_sum (P : Frame κ ι R) (Q : Frame κ ι T)
    (b : κ → κ → ℂ) {m : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ T)
    (hd : ∀ i j, i ≠ j → b i j = 0) (hb : ∀ i, m * ‖b i i‖ ≤ P.r i * Q.r i) :
    m * (∑ i, ∑ j, ‖b i j‖) ≤ R*T := by
  classical
  apply le_trans _ (lengths P Q hr ht)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · exact hb i
  · intro j _ h
    rw [hd i j (Ne.symm h), norm_zero]
  · simp

variable {τ : Type} [Fintype τ]

noncomputable def total (b : κ → τ → ℂ) : ℝ := ∑ i, ∑ j, ‖b i j‖

theorem total_nonneg (b : κ → τ → ℂ) : 0 ≤ total b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem total_add (x y : κ → τ → ℂ) : total (x+y) ≤ total x + total y := by
  rw [total, total, total, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => norm_add_le _ _

theorem both_prices {m d : ℝ} (x y : κ → τ → ℂ) (hm : 0 ≤ m)
    (hx : m * total x ≤ R*T) (hy : m * total y ≤ d*(R*T)) :
    m * total (x+y) ≤ (d+1)*(R*T) := by
  apply (mul_le_mul_of_nonneg_left (total_add _ _) hm).trans
  linarith

end ExteriorRead

#print axioms ExteriorRead.lengths
#print axioms ExteriorRead.direct_sum
#print axioms ExteriorRead.total
#print axioms ExteriorRead.total_nonneg
#print axioms ExteriorRead.total_add
#print axioms ExteriorRead.both_prices
