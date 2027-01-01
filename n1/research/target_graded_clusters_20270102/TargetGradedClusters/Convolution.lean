import TargetGradedClusters.Triples

/-! Signed coefficient convolution for distinguishable occurrences. Normalization refers to the empty word. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
abbrev Table (J : Type*) := Finset J → ℂ

def unitTable : Table J := fun s => if s = ∅ then 1 else 0

def Pure (F : Table J) : Prop := ∀ s, F s ≠ 0 → parity p s = 1

def conv (F G : Table J) : Table J := fun s =>
  ∑ a ∈ s.powerset, shuffle p a (s \ a) * F a * G (s \ a)

theorem conv_unit (F : Table J) : conv p F unitTable = F := by
  funext s
  unfold conv
  rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl _))]
  · simp [unitTable,right_empty]
  · intro a ha ne
    have e : s \ a ≠ ∅ := fun h => ne (Subset.antisymm (mem_powerset.mp ha)
      (sdiff_eq_empty_iff_subset.mp h))
    simp [unitTable,e]

theorem unit_conv (F : Table J) : conv p unitTable F = F := by
  funext s
  unfold conv
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [unitTable,left_empty]
  · intro a _ ne
    simp [unitTable,ne]

theorem conv_swap (F G : Table J) (h : Pure p G) : conv p F G = conv p G F := by
  funext s
  unfold conv
  apply sum_nbij' (s \ ·) (s \ ·)
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ a => Finset.sdiff_sdiff_eq_self (mem_powerset.mp a)
  · exact fun _ a => Finset.sdiff_sdiff_eq_self (mem_powerset.mp a)
  · intro a ha
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)]
    by_cases e : G (s \ a) = 0
    · simp [e]
    rw [even_commutes p Finset.disjoint_sdiff (h _ e),mul_right_comm]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.Table
#print axioms TargetGradedClusters.unitTable
#print axioms TargetGradedClusters.Pure
#print axioms TargetGradedClusters.conv
#print axioms TargetGradedClusters.conv_unit
#print axioms TargetGradedClusters.unit_conv
#print axioms TargetGradedClusters.conv_swap
