import ConnectedGas.Truncate

/-! An exponential in the size of the root set closes the induction. Only the actual weighted site incidence is required. Neither a volume factor nor a count of plane trees enters. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [Fintype I]

variable {a R : ℝ} (ha : 0 ≤ a)
    (priceAt : ∀ s, (∑ i, if s ∈ A i then p i * Real.exp (a * (A i).card) else 0) ≤ R)
    (small : 1+R ≤ Real.exp a)

omit [Fintype I] in
include ha in
theorem union_price (D : Finset T) :
    Real.exp (a * (S ∪ D).card) ≤ Real.exp (a * S.card) * Real.exp (a * D.card) := by
  rw [← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Finset.card_union_le S D) ha)

include hp ha priceAt in
theorem one_site (N : ℕ)
    (previous : ∀ S, partialSum A S p N ≤ Real.exp (a * S.card)) :
    positive A S p (N+1) ≤ positive A (S.erase s) p (N+1) +
      Real.exp (a * (S.erase s).card) * R := by
  refine (positive_le A S s p hp N).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (priceAt s) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : s ∈ A i
  · rw [if_pos h,if_pos h,mul_left_comm _ (p i)]
    exact mul_le_mul_of_nonneg_left
      ((previous _).trans (union_price _ ha _)) (hp i)
  · simp only [if_neg h,mul_zero,le_refl]

include hp ha priceAt small in
theorem forest (N : ℕ) :
    partialSum A S p N ≤ Real.exp (a * S.card) := by
  induction N generalizing S with
  | zero =>
    rw [split,positive,Finset.range_zero,Finset.sum_empty,zero_add]
    exact Real.one_le_exp_iff.mpr (by positivity)
  | succ N prev =>
    induction S using Finset.induction_on with
    | empty => simp only [split,no_roots,Finset.card_empty,Nat.cast_zero,mul_zero,
        Real.exp_zero,zero_add,le_refl]
    | @insert s S hs ih =>
      have b := one_site A (insert s S) s p hp ha priceAt N prev
      rw [Finset.erase_insert hs] at b
      rw [split,Finset.card_insert_of_notMem hs,Nat.cast_add,Nat.cast_one,mul_add,mul_one,
        Real.exp_add]
      rw [split] at ih
      refine (add_le_add_left b 1).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left small (Real.exp_pos _).le)
      rw [mul_add,mul_one]
      linarith

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.union_price
#print axioms XuGap.ConnectedGas.one_site
#print axioms XuGap.ConnectedGas.forest
