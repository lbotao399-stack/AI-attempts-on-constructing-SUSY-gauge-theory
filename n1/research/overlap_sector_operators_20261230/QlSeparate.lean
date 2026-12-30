import QlBasic

/-!
# A continuous functional detecting a point outside a closed graph
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem split (F : H × H →L[ℂ] ℂ) : ∃ u w : H, ∀ p : H × H,
    F p = ⟪u,p.1⟫_ℂ + ⟪w,p.2⟫_ℂ := by
  let a := F.comp (ContinuousLinearMap.inl ℂ H H)
  let b := F.comp (ContinuousLinearMap.inr ℂ H H)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm a,(InnerProductSpace.toDual ℂ H).symm b,?_⟩
  rintro ⟨x,y⟩
  rw [InnerProductSpace.toDual_symm_apply,InnerProductSpace.toDual_symm_apply]
  change F (x,y) = F (x,0) + F (0,y)
  rw [← map_add]
  simp

#print axioms ChargeLift.split
end ChargeLift
