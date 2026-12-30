import AmBridge

/-!
# Transfer the compressed identity through a bounded intertwiner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem projected_right (s : Seed T) (h : Single T C)
    (p : X ∈ localPoly T) (r : D ∈ localPoly T) :
    ⟪(D T.Ω : T.H),(proj T (X (image s h)) : T.H)⟫_ℂ =
    ⟪(D (image s (star_test s h)) : T.H),(proj T (X T.Ω) : T.H)⟫_ℂ := by
  rw [← move_image s (star_test s h) r,ContinuousLinearMap.adjoint_inner_left,move_proj s h,
    move_image s h p]

theorem swap_vacuum (s : Seed T) (h : Single T B) (k : Single T C)
    (q : A ∈ localPoly T) (r : D ∈ localPoly T) (d : IsAdj A D)
    (e : ⟪B.adjoint T.Ω,(A (image s k) : T.H)⟫_ℂ =
           ⟪(D (image s (star_test s k)) : T.H),B T.Ω⟫_ℂ) :
    ⟪(D T.Ω : T.H),B (C T.Ω)⟫_ℂ = ⟪(D T.Ω : T.H),C (B T.Ω)⟫_ℂ := by
  rw [← move_image s (star_test s k) r,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left] at e
  rw [← e]
  obtain ⟨u,j,z⟩ := strong s h (image s k)
  rw [z A q,d,j]
  rfl

#print axioms MixedVacuum.projected_right
#print axioms MixedVacuum.swap_vacuum
end MixedVacuum
