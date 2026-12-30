import XuGap.CommonDimensionInput

/-! # Countable spanning set of the actual classical quotient labels -/

noncomputable section
open LatticeGap Set
namespace XuGap.CommonOS

theorem label_span : ∃ B : Set Label, B.Countable ∧ Submodule.span ℂ B = ⊤ := by
  let b := fun n => Module.finBasis ℂ (Label.dim n)
  let B := ⋃ n, Set.range (fun i => (b n i).val)
  refine ⟨B,countable_iUnion (fun n => countable_range _),top_unique ?_⟩
  intro V _
  obtain ⟨n,hV⟩ := label_exists_dim V
  let E := Submodule.span ℂ B
  have h : Submodule.span ℂ (Set.range (b n)) ≤ E.comap (Label.dim n).subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨n,i,rfl⟩)
  rw [(b n).span_eq] at h
  exact h (show (⟨V,hV⟩ : Label.dim n) ∈ (⊤ : Submodule ℂ (Label.dim n)) from Submodule.mem_top)

#print axioms XuGap.CommonOS.label_span

end XuGap.CommonOS
