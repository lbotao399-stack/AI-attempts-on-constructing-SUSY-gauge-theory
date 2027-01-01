import GaussianProjection.Permutation

/-! Every coordinate injection, including an empty selection or empty complement, has its exact inherited marginal. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

omit [DecidableEq G] [DecidableEq I] [Fintype G] [Fintype I] in
theorem complete (loc : I ↪ G) :
    ∃ e : (I ⊕ (↑(Set.range loc)ᶜ)) ≃ G, ∀ i, e (.inl i) = loc i := by
  classical
  let u := Equiv.ofInjective loc loc.injective
  let v := Equiv.sumCongr u (Equiv.refl (↑(Set.range loc)ᶜ))
  exact ⟨v.trans (Equiv.sumCompl (· ∈ Set.range loc)),fun _ => rfl⟩

theorem project (p : C.PosDef) (loc : I ↪ G) :
    Measure.map (fun z : G → ℝ => z ∘ loc) (originalGaussianMeasure944 C⁻¹) =
      originalGaussianMeasure944 (C.submatrix loc loc)⁻¹ := by
  classical
  obtain ⟨e,h⟩ := complete loc
  have he := first (p.submatrix e.injective)
  rw [← reorder e p,Measure.map_map (by fun_prop) (by fun_prop)] at he
  have u : (C.submatrix e e).toBlocks₁₁ = C.submatrix loc loc := by
    ext i j
    change C (e (.inl i)) (e (.inl j)) = C (loc i) (loc j)
    rw [h,h]
  rw [u] at he
  simpa only [Function.comp_def,h] using he

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.complete
#print axioms XuGap.GaussianProjection.project
