import TargetThinNull.Top

/-! Use only a basis of the image at the top weight. Representatives are kept in the full, unprojected space. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H K : Submodule ℂ E} {Y : ℕ → Submodule ℂ E}
open Submodule
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

theorem image_basis [FiniteDimensional ℂ B] (P : E →ₗ[ℂ] B) (H : Submodule ℂ E) :
    ∃ r : Fin (Module.finrank ℂ (H.map P)) → H,
      LinearIndependent ℂ (fun j => P (r j)) ∧
      span ℂ (Set.range fun j => P (r j)) = H.map P := by
  let d := Module.finrank ℂ (H.map P)
  let b := Module.finBasis ℂ (H.map P)
  have a : ∀ j : Fin d, ∃ x : H, P x = b j := by
    intro j
    obtain ⟨x,hx,ex⟩ := (b j).2
    exact ⟨⟨x,hx⟩,ex⟩
  choose r hr using a
  refine ⟨r,?_⟩
  have e : (fun j => P (r j)) = (H.map P).subtype ∘ b := funext hr
  rw [e,Set.range_comp,← map_span,b.span_eq,Submodule.map_top,range_subtype]
  exact ⟨b.linearIndependent.map' _ (ker_subtype _),rfl⟩

theorem adjust {I : Type} {a u : I → B} {N : Submodule ℂ B}
    (s : span ℂ (Set.range a) ⊔ N = ⊤) (e : ∀ i, u i - a i ∈ N) :
    span ℂ (Set.range u) ⊔ N = ⊤ := by
  rw [eq_top_iff,← s]
  refine sup_le (span_le.mpr ?_) le_sup_right
  rintro _ ⟨i,rfl⟩
  have g := (show N ≤ span ℂ (Set.range u) ⊔ N from le_sup_right) (e i)
  simpa using sub_mem
    ((show span ℂ (Set.range u) ≤ span ℂ (Set.range u) ⊔ N from le_sup_left)
      (subset_span (Set.mem_range_self i))) g

end
end TargetThinNull

#print axioms TargetThinNull.image_basis
#print axioms TargetThinNull.adjust
