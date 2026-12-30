import AmClaim
import IrInsert

/-!
# Compact vectors and polynomial density in the Hilbert norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem vector_iff (u : T.U.smooth) : u ∈ T.localVectors ↔
    ∃ A ∈ localPoly T, A T.Ω = u := by
  constructor
  · intro h
    unfold Theory.localVectors at h
    induction h using Submodule.span_induction with
    | mem v e =>
      obtain ⟨l,d,rfl⟩ := e
      exact ⟨word T l,Submodule.subset_span ⟨l,d,rfl⟩,rfl⟩
    | zero => exact ⟨0,(localPoly T).zero_mem,rfl⟩
    | add u v _ _ a b =>
      obtain ⟨A,hA,rfl⟩ := a
      obtain ⟨B,hB,rfl⟩ := b
      exact ⟨_,(localPoly T).add_mem hA hB,rfl⟩
    | smul c u _ a =>
      obtain ⟨A,hA,rfl⟩ := a
      exact ⟨_,(localPoly T).smul_mem c hA,rfl⟩
  · rintro ⟨A,p,rfl⟩
    unfold localPoly at p
    induction p using Submodule.span_induction with
    | mem v e =>
      obtain ⟨l,d,rfl⟩ := e
      exact Submodule.subset_span ⟨l,d,rfl⟩
    | zero => exact T.localVectors.zero_mem
    | add u v _ _ a b => exact T.localVectors.add_mem a b
    | smul c u _ a => exact T.localVectors.smul_mem c a

theorem total (s : Seed T) {u v : T.H}
    (h : ∀ A ∈ localPoly T, ⟪(A T.Ω : T.H),u⟫_ℂ = ⟪(A T.Ω : T.H),v⟫_ℂ) : u = v := by
  have e : (fun w : T.H => ⟪w,u⟫_ℂ) = fun w : T.H => ⟪w,v⟫_ℂ := by
    refine Continuous.ext_on s.total (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨A,p,rfl⟩ := (vector_iff w).mp hw
    exact h A p
  exact ext_inner_left ℂ (congrFun e)

theorem maps (s : Seed T) {f g : T.H → T.H} (a : Continuous f) (b : Continuous g)
    (h : ∀ A ∈ localPoly T, f (A T.Ω) = g (A T.Ω)) : f = g := by
  refine Continuous.ext_on s.total a b ?_
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨A,p,rfl⟩ := (vector_iff w).mp hw
  exact h A p

#print axioms MixedVacuum.vector_iff
#print axioms MixedVacuum.total
#print axioms MixedVacuum.maps
end MixedVacuum
