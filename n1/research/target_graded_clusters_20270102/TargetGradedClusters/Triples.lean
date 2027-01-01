import TargetGradedClusters.Shuffle

/-! The two splittings into three ordered non-overlapping groups agree, including empty groups. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
theorem triples (s : Finset J) (f : Finset J → Finset J → Finset J → ℂ) :
    (∑ t ∈ s.powerset, ∑ a ∈ t.powerset, f a (t \ a) (s \ t)) =
    ∑ a ∈ s.powerset, ∑ b ∈ (s \ a).powerset, f a b ((s \ a) \ b) := by
  rw [sum_sigma',sum_sigma']
  apply sum_nbij' (fun t => ⟨t.snd,t.fst \ t.snd⟩)
    (fun t => ⟨t.fst ∪ t.snd,t.fst⟩)
  · rintro ⟨t,a⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1,sdiff_subset_sdiff h.1 (Subset.refl _)⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset),subset_union_left⟩
  · rintro ⟨t,a⟩ h
    simp only [mem_sigma,mem_powerset] at h
    simp only [union_sdiff_of_subset h.2]
  · rintro ⟨a,b⟩ h
    simp only [mem_sigma,mem_powerset] at h
    have e : (a ∪ b) \ a = b := by
      ext i
      have e' : i ∈ b → i ∉ a := fun q => (mem_sdiff.mp (h.2 q)).2
      simp only [mem_sdiff,mem_union]
      tauto
    simp only [e]
  · rintro ⟨t,a⟩ h
    simp only [mem_sigma,mem_powerset] at h
    have e : (s \ a) \ (t \ a) = s \ t := by
      ext i
      have e' : i ∈ a → i ∈ t := @h.2 i
      simp only [mem_sdiff]
      tauto
    simp only [e]

end
end TargetGradedClusters

#print axioms TargetGradedClusters.triples
