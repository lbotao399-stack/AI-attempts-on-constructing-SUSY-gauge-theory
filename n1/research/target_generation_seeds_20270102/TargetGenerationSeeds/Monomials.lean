import TargetGenerationSeeds.Coverage

/-! The generating list consists of actual finite ordered products of link entries and gluino components. No commutativity of the gluino algebra is assumed. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction
abbrev Letter := ((Point × Fin 4) × Fin 2 × Fin 2) ⊕ (Point × Fin 4 × Fin 3)

def letter : Letter → Bare
  | .inl e => ⟨fun U => algebraMap ℂ Gluinos ((U e.1).val e.2.1 e.2.2),
    Algebra.subset_adjoin (s := letters) (Or.inl ⟨e,rfl⟩)⟩
  | .inr q => ⟨fun _ => bareGluino q,
    Algebra.subset_adjoin (s := letters) (Or.inr ⟨q,rfl⟩)⟩

def monomial (l : List Letter) : Bare := (l.map letter).prod

theorem represented (x : Links → Gluinos) (h : x ∈ Submonoid.closure letters) :
    ∃ l, (monomial l).val = x := by
  induction h using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨e,rfl⟩|⟨q,rfl⟩
    · exact ⟨[.inl e],by simp [monomial,letter]⟩
    · exact ⟨[.inr q],by simp [monomial,letter]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l,rfl⟩ := hx
    obtain ⟨t,rfl⟩ := hy
    exact ⟨l ++ t,by simp [monomial]⟩

theorem monomials_span : Submodule.span ℂ (Set.range monomial) = ⊤ := by
  let f := Bare.toSubmodule.subtype
  have inj : Function.Injective f := Submodule.subtype_injective _
  apply Submodule.map_injective_of_injective inj
  rw [Submodule.map_span,Submodule.map_subtype_top]
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => by
      obtain ⟨x,_,rfl⟩ := h
      exact x.property
  · have e : Bare.toSubmodule =
        Submodule.span ℂ (Submonoid.closure letters : Set (Links → Gluinos)) :=
      Algebra.adjoin_eq_span ℂ letters
    refine e.le.trans (Submodule.span_mono ?_)
    intro x hx
    obtain ⟨l,rfl⟩ := represented x hx
    exact ⟨_,⟨l,rfl⟩,rfl⟩

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.Letter
#print axioms TargetGenerationSeeds.letter
#print axioms TargetGenerationSeeds.monomial
#print axioms TargetGenerationSeeds.represented
#print axioms TargetGenerationSeeds.monomials_span
