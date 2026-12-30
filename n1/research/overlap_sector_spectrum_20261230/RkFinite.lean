import RkGram

/-! Finite-dimensionality reduces any separating family to finitely many profiles. -/
noncomputable section
open Module
namespace SectorRank
variable {V E ι A : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

theorem finite_profiles (b : Basis ι ℂ V) (F : A → V →ₗ[ℂ] E) :
    ∃ s : Finset A, LinearMap.ker (gram b s F) = nullSpace F := by
  classical
  let K (s : Finset A) := LinearMap.ker (gram b s F)
  let d (s : Finset A) := finrank ℂ (K s)
  obtain ⟨s,hs⟩ := Nat.sInf_mem (Set.range_nonempty d)
  have small (t : Finset A) : d s ≤ d t := by
    rw [hs]
    exact Nat.sInf_le (Set.mem_range_self t)
  refine ⟨s,le_antisymm ?_ ?_⟩
  · intro v hv
    apply (Submodule.mem_iInf (fun a => LinearMap.ker (F a))).mpr
    intro a
    have inc : K (insert a s) ≤ K s := by
      intro x hx
      exact (gram_kernel _ _ _ _).mpr fun i hi =>
        (gram_kernel _ _ _ _).mp hx i (Finset.mem_insert_of_mem hi)
    have eq := Submodule.eq_of_le_of_finrank_le inc (small (insert a s))
    have hx : v ∈ K (insert a s) := eq.symm ▸ (show v ∈ K s from hv)
    exact (gram_kernel _ _ _ _).mp hx a (Finset.mem_insert_self _ _)
  · intro v hv
    exact (gram_kernel _ _ _ _).mpr fun a _ => (Submodule.mem_iInf (fun i => LinearMap.ker (F i))).mp hv a

#print axioms SectorRank.finite_profiles
end SectorRank
