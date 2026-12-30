import AmCore
import AmStar

/-!
# Use the adjoint on the local bra to extend to any smooth ket
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B : T.H →L[ℂ] T.H}

theorem extend (s : Seed T) (h : Single T B)
    (g : ∀ v : T.U.smooth, B (v : T.H) ∈ T.U.smooth)
    (k : ∀ w : T.U.smooth, (ContinuousLinearMap.adjoint B) (w : T.H) ∈ T.U.smooth) :
    Strong T B := by
  intro v
  let u : T.U.smooth := ⟨_,g v⟩
  refine ⟨u,rfl,?_⟩
  intro A p
  obtain ⟨D,q,e⟩ := dual s p
  apply total s
  intro X m
  let w := X T.Ω
  have y : w ∈ T.localVectors := (vector_iff w).mpr ⟨X,m,rfl⟩
  let a : T.U.smooth := ⟨_,k w⟩
  have f := core s (star_test s h) y (u := a) rfl q
  change ⟪(w : T.H),B (A v : T.H)⟫_ℂ = ⟪(w : T.H),(A u : T.H)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change ⟪(a : T.H),(A v : T.H)⟫_ℂ = _
  rw [e v a,← f,ContinuousLinearMap.adjoint_inner_left,e u w]

#print axioms MixedVacuum.extend
end MixedVacuum
