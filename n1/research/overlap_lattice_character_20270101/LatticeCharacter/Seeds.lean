import LatticeCharacter.Projection

/-! Use only the given generating list, projected independently in each slot. No closure of that list under the quarter turn is assumed. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LatticeCharacter

def seeds (G : Set Label) : Set Label :=
  {V | ∃ (z : ℂ) (W : Label), Root z ∧ W ∈ G ∧ V = project z W}

theorem seeds_span {G : Set Label} (span : Submodule.span ℂ G = ⊤) :
    Submodule.span ℂ (seeds G) = ⊤ := by
  apply top_unique
  rw [← span]
  refine Submodule.span_le.mpr ?_
  intro V h
  let S := Submodule.span ℂ (seeds G)
  have p : ∀ z : ℂ, Root z → project z V ∈ S :=
    fun z hz => Submodule.subset_span ⟨z,V,hz,h,rfl⟩
  have b := S.add_mem (S.add_mem (S.add_mem (p 1 (Or.inl rfl)) (p (-1) (Or.inr (Or.inl rfl))))
    (p Complex.I (Or.inr (Or.inr (Or.inl rfl))))) (p (-Complex.I) (Or.inr (Or.inr (Or.inr rfl))))
  rw [resolve] at b
  have c := S.smul_mem ((4:ℂ)⁻¹) b
  rwa [inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)] at c

end LatticeCharacter

#print axioms LatticeCharacter.seeds_span
