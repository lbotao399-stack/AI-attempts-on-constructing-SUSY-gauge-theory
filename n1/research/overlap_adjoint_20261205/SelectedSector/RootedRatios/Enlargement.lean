import RootedRatios.Reserve

/-! Pay once per selected support for every additional forbidden site. Overlap can only reduce that count. -/
namespace XuGap.RootedRatios
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 (Site)
open IndependentRatios (Vacuum Inserted Separated)
open RatioGas (attached pointed volume)
open scoped Classical
variable {I : Type} {m : ℕ} [NeZero m] (A : I → Finset (Site m))
    (D S : Finset (Site m)) (z : Site m)
    (b : Finset I → ℂ) {r : ℕ} {R : ℝ}
    (h : Vacuum A r 1 R b)
variable (p : I → ℝ) (q : RatioGas.Control A r p 1 R)
    (f : Finset I → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (estimate : ∀ v, ‖f v‖ ≤ C * ∏ i ∈ v, p i)

include q in
theorem enlargement (u : Finset I) :
    Real.exp (2*R*(u.biUnion A ∪ S).card) ≤
      Real.exp (2*R*S.card) * ∏ i ∈ u, Real.exp (2*R*(A i).card) := by
  have t : ((u.biUnion A ∪ S).card:ℝ) ≤ (S.card:ℝ) + ∑ i ∈ u, ((A i).card:ℝ) := by
    exact_mod_cast (Finset.card_union_le (u.biUnion A) S).trans
      ((Nat.add_le_add_right (Finset.card_biUnion_le) S.card).trans_eq (Nat.add_comm _ _))
  rw [← Real.exp_sum,← Real.exp_add,← Finset.mul_sum,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t (mul_nonneg (by norm_num) q.1.le))

include h q hc estimate in
theorem row_bound (u : Finset I) :
    ‖rest A S D f b u‖ ≤
      C * Real.exp (2*R*S.card) * ‖total A D b‖ * extra A S p R u := by
  have n := mul_nonneg (mul_nonneg hc (Real.exp_nonneg (2*R*S.card))) (norm_nonneg (total A D b))
  unfold rest
  split
  · rw [norm_zero]
    exact mul_nonneg n (extra_nn A S p q u)
  next v =>
    unfold row
    split
    next e =>
      rw [norm_mul,extra,if_neg v,sub_zero,RatioGas.bill,if_pos e.1]
      have k := ((stable A D b h).2 (u.biUnion A ∪ S)).1
      have a := k.trans (mul_le_mul_of_nonneg_right (enlargement A S p q u) (norm_nonneg _))
      refine (mul_le_mul (estimate u) a (norm_nonneg _) ((norm_nonneg _).trans (estimate u))).trans_eq ?_
      simp only [raised,Finset.prod_mul_distrib]
      ring
    rw [norm_zero]
    exact mul_nonneg n (extra_nn A S p q u)

end
end XuGap.RootedRatios
#print axioms XuGap.RootedRatios.enlargement
#print axioms XuGap.RootedRatios.row_bound
