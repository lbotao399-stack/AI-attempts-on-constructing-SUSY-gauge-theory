import TargetLabelMotion.Basis

/-! Select distinct actual rows. Arbitrary linear functionals on the output are unnecessary. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

/-- No finiteness or enumeration assumption is imposed on the pool. -/
theorem select {R : Type} (v : R → Index → ℂ)
    (h : ∀ a b : Index → ℂ, (∀ r, v r ⬝ᵥ a = v r ⬝ᵥ b) → a = b) :
    ∃ q : Index → R, Function.Injective q ∧ (Matrix.of (v ∘ q)).det ≠ 0 := by
  classical
  obtain ⟨κ,f,hf,hs,hi⟩ := exists_linearIndependent' ℂ v
  haveI := hi.finite
  letI := Fintype.ofFinite κ
  let A : Matrix κ Index ℂ := Matrix.of (v ∘ f)
  have inj : Function.Injective A.mulVec := by
    intro a b hab
    apply h
    intro r
    have hr : v r ∈ Submodule.span ℂ (Set.range (v ∘ f)) := by
      rw [hs]
      exact Submodule.subset_span ⟨r,rfl⟩
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ a = x ⬝ᵥ b)
      ?_ ?_ ?_ ?_ hr
    · rintro x ⟨i,rfl⟩
      exact congrFun hab i
    · simp
    · intro x y _ _ hx hy
      rw [add_dotProduct,add_dotProduct,hx,hy]
    · intro z x _ hx
      rw [smul_dotProduct,smul_dotProduct,hx]
  have upper := hi.fintype_card_le_finrank
  have lower := (Matrix.mulVec_injective_iff.mp inj).fintype_card_le_finrank
  rw [Module.finrank_pi] at upper lower
  let e := Fintype.equivOfCardEq (le_antisymm lower upper)
  refine ⟨f ∘ e,hf.comp e.injective,?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro a b he
  apply inj
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j

end
end TargetLabelMotion

#print axioms TargetLabelMotion.select
