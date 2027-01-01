import TargetGradedClusters.Perturb

/-! A common polynomial in the ordinary bounds controls every connected coefficient. The small factor occurs once. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}
variable [Fintype J]
def budget (J : Type*) [Fintype J] (K : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, ‖(-1:ℂ)^j / ((j:ℂ)+1)‖ * block J K (j+1)

theorem series_diff (q : ∀ i, 0 ≤ w i) (l : 0 ≤ K) (v : 0 ≤ L)
    (f : F ∅ = 1) (g : G ∅ = 1) (h : Bound w K F) (k : Bound w K G)
    (e : Bound w L (F-G)) (n : ℕ) :
    Bound w (budget J K n * L) (series p F n - series p G n) := by
  induction n with
  | zero =>
    simpa [budget,series] using Bound.zero w
  | succ n ih =>
    have d : Bound w L ((F-unitTable) - (G-unitTable)) := by rwa [sub_sub_sub_cancel_right]
    have b := powers_diff p q l v (h.cut f) (k.cut g) d (n+1)
    rw [series,series,add_sub_add_comm,← smul_sub]
    apply (ih.add (b.scale _)).raise q
    unfold budget
    rw [sum_range_succ]
    exact le_of_eq (by ring)

def constantLog (J : Type*) [Fintype J] (K : ℝ) :=
  budget J (max K (K*K)) (Fintype.card J)

theorem cost_log (J : Type*) [Fintype J] (K : ℝ) : 0 ≤ constantLog J K := by
  have a := cost_nonneg J
  have b : 0 ≤ max K (K*K) := le_max_of_le_right (mul_self_nonneg _)
  unfold constantLog budget
  apply sum_nonneg
  intro i _
  unfold block
  positivity

theorem perturb (q : ∀ i, 0 ≤ w i) (v : 0 ≤ L) (f : F ∅ = 1) (b : Pure p F)
    (h : Bound w K F) {A : Finset J} (e : Bound w L (F - splitValue p A F))
    {s : Finset J} (d : Crosses A s) :
    ‖connected p F s‖ ≤ constantLog J K * L * ∏ i ∈ s, w i := by
  have z : 0 ≤ max K (K*K) := le_max_of_le_right (mul_self_nonneg _)
  have g : splitValue p A F ∅ = 1 := by simp [splitValue,left_empty,f]
  have u := series_diff p q z v f g (h.raise q (le_max_left _ _))
    ((h.split p A).raise q (le_max_right _ _)) e (Fintype.card J) s
  change ‖connected p F s - connected p (splitValue p A F) s‖ ≤ _ at u
  rwa [mixed_zero p f b d,sub_zero] at u

end
end TargetGradedClusters

#print axioms TargetGradedClusters.budget
#print axioms TargetGradedClusters.series_diff
#print axioms TargetGradedClusters.constantLog
#print axioms TargetGradedClusters.cost_log
#print axioms TargetGradedClusters.perturb
