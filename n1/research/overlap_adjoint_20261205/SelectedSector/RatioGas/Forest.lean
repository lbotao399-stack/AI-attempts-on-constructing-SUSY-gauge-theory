import RatioGas.Delete

/-! Finite distinct subsets rooted on a general set cost the exponential of its size. At a single site the nonempty part costs only the one-site price. -/
namespace XuGap.RatioGas
noncomputable section
open scoped BigOperators

open scoped Classical
variable {I T : Type} [DecidableEq T] (A : I → Finset T) (S : Finset T) (z : T)
    {u v K : Finset I} {i : I}
variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
variable [DecidableEq I]
variable {a R : ℝ} (ha : 0 ≤ a)
  (site : ∀ z (K : Finset I), (∀ i ∈ K, z ∈ A i) →
    ∑ i ∈ K, p i * Real.exp (a*(A i).card) ≤ R)
  (small : 1+R ≤ Real.exp a)

include hp ha site in
theorem step (K : Finset I)
    (prev : ∀ i ∈ K, ∀ S, forest A S p (K.erase i) ≤ Real.exp (a*S.card)) :
    forest A (insert z S) p K ≤ forest A S p K + Real.exp (a*S.card)*R := by
  refine (delete A S z p hp K).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (site z (K.filter (fun i => z ∈ A i))
    (fun _ h => (Finset.mem_filter.mp h).2)) (Real.exp_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_left_comm _ (p i)]
  exact mul_le_mul_of_nonneg_left
    ((prev i (Finset.mem_filter.mp hi).1 _).trans (ConnectedGas.union_price S ha _)) (hp i)

omit [DecidableEq I] in
include hp ha site small in
theorem bound (K : Finset I) : forest A S p K ≤ Real.exp (a*S.card) := by
  induction K using Finset.strongInductionOn generalizing S with
  | _ K outer =>
    induction S using Finset.induction_on with
    | empty => simp only [vacant,Finset.card_empty,Nat.cast_zero,mul_zero,Real.exp_zero,le_refl]
    | @insert z S h ih =>
      have k := step A S z p hp ha site K (fun _ hi S => outer _ (Finset.erase_ssubset hi) S)
      rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
      refine k.trans (le_trans ?_ (mul_le_mul_of_nonneg_left small (Real.exp_nonneg _)))
      rw [mul_add,mul_one]
      exact add_le_add ih le_rfl

omit [DecidableEq I] in
include hp ha site small in
theorem point (K : Finset I) : forest A {z} p K ≤ 1+R := by
  have b := step A ∅ z p hp ha site K (fun i _ S => bound A S p hp ha site small (K.erase i))
  simpa [vacant] using b

end
end XuGap.RatioGas
#print axioms XuGap.RatioGas.step
#print axioms XuGap.RatioGas.bound
#print axioms XuGap.RatioGas.point
