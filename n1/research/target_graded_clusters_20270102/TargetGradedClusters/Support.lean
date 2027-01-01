import TargetGradedClusters.Even

/-! Connected coefficients cannot acquire a mark absent from the generating series. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
def restrictTo (A : Finset J) (F : Table J) : Table J :=
  fun s => if s ⊆ A then F s else 0

theorem pure_part {F : Table J} (b : Pure p F) (A : Finset J) :
    Pure p (restrictTo A F) := by
  intro s h
  exact b s fun l => h (by simp [restrictTo,l])

theorem unit_part {F : Table J} (f : F ∅ = 1) (A : Finset J) :
    restrictTo A F ∅ = 1 := by simp [restrictTo,f]

theorem off_power {F : Table J} {j : J} (h : ∀ s, j ∈ s → F s = 0) (n : ℕ)
    (s : Finset J) (l : j ∈ s) : power p F n s = 0 := by
  induction n generalizing s with
  | zero => simp [power,unitTable,(show s.Nonempty from ⟨j,l⟩).ne_empty]
  | succ n ih =>
    rw [power,conv]
    refine sum_eq_zero fun a _ => ?_
    by_cases e : j ∈ a
    · rw [h a e,mul_zero,zero_mul]
    rw [ih _ (mem_sdiff.mpr ⟨l,e⟩),mul_zero]

theorem off_log [Fintype J] (F : Table J) {s A : Finset J} (h : ¬ s ⊆ A) :
    connected p (restrictTo A F) s = 0 := by
  obtain ⟨j,l,e⟩ := not_subset.mp h
  have q : ∀ t, j ∈ t → (restrictTo A F - unitTable : Table J) t = 0 := by
    intro t ht
    have d : ¬ t ⊆ A := fun r => e (r ht)
    simp [restrictTo,unitTable,d,(show t.Nonempty from ⟨j,ht⟩).ne_empty]
  unfold connected
  generalize Fintype.card J = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series,Pi.add_apply,ih,Pi.smul_apply,off_power p q _ s l,smul_zero,add_zero]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.restrictTo
#print axioms TargetGradedClusters.pure_part
#print axioms TargetGradedClusters.unit_part
#print axioms TargetGradedClusters.off_power
#print axioms TargetGradedClusters.off_log
