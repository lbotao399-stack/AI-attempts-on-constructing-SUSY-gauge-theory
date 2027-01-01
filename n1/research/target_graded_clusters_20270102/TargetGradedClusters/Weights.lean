import TargetGradedClusters.Bounds

/-! Uniform powerset budget for the signed product of two arrays. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}
variable [Fintype J]
def cost (J : Type*) [Fintype J] := (2:ℝ) ^ Fintype.card J

omit [LinearOrder J] in
theorem cost_nonneg (J : Type*) [Fintype J] : 0 ≤ cost J := by unfold cost; positivity

theorem Bound.mul (h : Bound w K F) (k : Bound w L G) :
    Bound w (cost J * K * L) (conv p F G) := by
  intro s
  let u := K*L*(∏ i ∈ s, w i)
  have b (a : Finset J) (ha : a ∈ s.powerset) :
      ‖shuffle p a (s \ a) * F a * G (s \ a)‖ ≤ u := by
    have e : (∏ i ∈ a, w i) * (∏ i ∈ s \ a, w i) = ∏ i ∈ s, w i := by
      rw [← prod_union Finset.disjoint_sdiff,union_sdiff_of_subset (mem_powerset.mp ha)]
    unfold u
    rw [norm_mul,norm_mul,shuffle_abs,one_mul,← e,mul_mul_mul_comm]
    exact mul_le_mul (h _) (k _) (norm_nonneg _) ((norm_nonneg _).trans (h _))
  have d : 0 ≤ u := (norm_nonneg _).trans (b ∅ (mem_powerset.mpr (empty_subset _)))
  have a : (s.powerset.card:ℝ) ≤ cost J := by
    rw [cost,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (card_le_univ _)
  refine (norm_sum_le _ _).trans ((sum_le_sum b).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right a d).trans_eq (by unfold u; ring)

end
end TargetGradedClusters

#print axioms TargetGradedClusters.cost
#print axioms TargetGradedClusters.cost_nonneg
#print axioms TargetGradedClusters.Bound.mul
