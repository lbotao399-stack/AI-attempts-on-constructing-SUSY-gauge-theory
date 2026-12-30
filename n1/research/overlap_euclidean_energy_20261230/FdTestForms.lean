import FdTestClaim

/-!
# Extend a sesquilinear identity from a generating family to its algebraic span
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem generating_form {I : Type} (F : I → T.U.smooth)
    (A B C D : T.U.smooth →ₗ[ℂ] T.H)
    (h : ∀ i j, ⟪A (F j),B (F i)⟫_ℂ = ⟪C (F j),D (F i)⟫_ℂ) :
    ∀ v ∈ Submodule.span ℂ (Set.range F), ∀ w ∈ Submodule.span ℂ (Set.range F),
      ⟪A w,B v⟫_ℂ = ⟪C w,D v⟫_ℂ := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      exact h i j
    | zero => simp
    | add x y _ _ p q => rw [map_add,map_add,inner_add_left,inner_add_left,p,q]
    | smul a x _ p => rw [map_smul,map_smul,inner_smul_left,inner_smul_left,p]
  | zero => intros; simp
  | add x y _ _ p q =>
    intro w hw
    rw [map_add,map_add,inner_add_right,inner_add_right,p w hw,q w hw]
  | smul a x _ p =>
    intro w hw
    rw [map_smul,map_smul,inner_smul_right,inner_smul_right,p w hw]

theorem generating_entry {I : Type} (F : I → T.U.smooth)
    (A B : Module.End ℂ T.U.smooth)
    (h : ∀ i j, ⟪(F j : T.H),(A (F i) : T.H)⟫_ℂ =
      ⟪(F j : T.H),(B (F i) : T.H)⟫_ℂ) :
    ∀ v ∈ Submodule.span ℂ (Set.range F), ∀ w ∈ Submodule.span ℂ (Set.range F),
      ⟪(w : T.H),(A v : T.H)⟫_ℂ = ⟪(w : T.H),(B v : T.H)⟫_ℂ :=
  generating_form F T.U.smooth.subtype (T.U.smooth.subtype ∘ₗ A)
    T.U.smooth.subtype (T.U.smooth.subtype ∘ₗ B) h

theorem generator_mem {I : Type} (F : I → T.U.smooth) (i : I) :
    F i ∈ Submodule.span ℂ (Set.range F) :=
  Submodule.subset_span (Set.mem_range_self i)

#print axioms FieldReconstruction.generating_form
#print axioms FieldReconstruction.generating_entry
#print axioms FieldReconstruction.generator_mem
end FieldReconstruction
