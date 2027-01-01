import TargetGradedClusters.Euler

/-! Additivity of the finite logarithm for two normalized even factors follows from the Euler equation. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
theorem pure_conv {F G : Table J} (b : Pure p F) (c : Pure p G) : Pure p (conv p F G) := by
  intro s h
  obtain ⟨a,ha,q⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 : F a ≠ 0 := fun z => q (by rw [z,mul_zero,zero_mul])
  have h2 : G (s \ a) ≠ 0 := fun z => q (by rw [z,mul_zero])
  have l : parity p (a ∪ (s \ a)) = parity p a * parity p (s \ a) :=
    prod_union Finset.disjoint_sdiff
  rwa [union_sdiff_of_subset (mem_powerset.mp ha),b _ h1,c _ h2,one_mul] at l

theorem constant (F G : Table J) : conv p F G ∅ = F ∅ * G ∅ := by simp [conv,left_empty]

theorem add_log [Fintype J] {F G : Table J} (f : F ∅ = 1) (g : G ∅ = 1)
    (b : Pure p F) (c : Pure p G) :
    connected p (conv p F G) = connected p F + connected p G := by
  have h : conv p F G ∅ = 1 := by rw [constant,f,g,one_mul]
  have d : deg (connected p (conv p F G)) = deg (connected p F + connected p G) := by
    apply conv_left_cancel p h
    rw [euler p h (pure_conv p b c),deg_conv,deg_add,conv_add]
    congr 1
    · rw [conv_swap p F G c,conv_assoc,euler p f b,conv_swap p (deg F) G c]
    · rw [conv_assoc,euler p g c]
  funext s
  by_cases hs : s = ∅
  · rw [hs,Pi.add_apply,connected,connected,connected,series_empty p h,
      series_empty p f,series_empty p g,add_zero]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    (nonempty_iff_ne_empty.mpr hs)) : (s.card:ℂ) ≠ 0) (congrFun d s)

end
end TargetGradedClusters

#print axioms TargetGradedClusters.pure_conv
#print axioms TargetGradedClusters.constant
#print axioms TargetGradedClusters.add_log
