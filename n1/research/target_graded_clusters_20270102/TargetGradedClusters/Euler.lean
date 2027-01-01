import TargetGradedClusters.Logarithm

/-! Cancellation at the empty coefficient and the exact Euler equation on the full finite set of marks. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem conv_left_cancel {F G H : Table J} (h : F ∅ = 1) (e : conv p F G = conv p F H) :
    G = H := by
  have a : conv p F (G - H) = 0 := by rw [conv_sub,e,sub_self]
  suffices G - H = 0 from sub_eq_zero.mp this
  funext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have z := congrFun a s
    rw [conv,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at z
    · simpa [left_empty,h] using z
    · intro t ht ne
      have ss : s \ t ⊂ s := by
        refine ⟨sdiff_subset,fun l => ?_⟩
        obtain ⟨i,h'⟩ := nonempty_iff_ne_empty.mpr ne
        exact (mem_sdiff.mp (l (mem_powerset.mp ht h'))).2 h'
      rw [ih _ ss,Pi.zero_apply,mul_zero]

theorem euler [Fintype J] {F : Table J} (h : F ∅ = 1) (b : Pure p F) :
    conv p F (deg (connected p F)) = deg F := by
  rw [connected,euler_partial p b]
  suffices conv p (power p (F - unitTable) (Fintype.card J)) (deg F) = 0 by
    rw [this,smul_zero,sub_zero]
  funext s
  unfold conv
  apply sum_eq_zero
  intro t ht
  by_cases e : s \ t = ∅
  · simp [e,deg]
  have := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  have := card_sdiff_add_card_eq_card (mem_powerset.mp ht)
  have := card_le_univ s
  rw [power_zeros p _ (by simp [unitTable,h]) _ _ (by omega),mul_zero,zero_mul]

theorem series_empty {F : Table J} (h : F ∅ = 1) (n : ℕ) : series p F n ∅ = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,Pi.add_apply,ih,Pi.smul_apply,
      power_zeros p _ (by simp [unitTable,h]) _ _ (by simp),smul_zero,add_zero]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.conv_left_cancel
#print axioms TargetGradedClusters.euler
#print axioms TargetGradedClusters.series_empty
