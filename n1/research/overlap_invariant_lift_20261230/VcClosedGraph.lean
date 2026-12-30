import AmFinal

/-!
# Boundedness of every everywhere defined adjoint pair
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


theorem bounded {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A D : H →ₗ[ℂ] H) (e : ∀ v w, ⟪w,A v⟫_ℂ = ⟪D w,v⟫_ℂ) :
    Continuous A := by
  apply LinearMap.continuous_of_isClosed_graph
  have r : (A.graph : Set (H × H)) =
      ⋂ w : H, {x : H × H | ⟪w,x.2⟫_ℂ = ⟪D w,x.1⟫_ℂ} := by
    ext x
    rw [Set.mem_iInter]
    change x.2 = A x.1 ↔ ∀ w : H, ⟪w,x.2⟫_ℂ = ⟪D w,x.1⟫_ℂ
    constructor
    · intro p w
      rw [p,e]
    · intro p
      exact ext_inner_left ℂ (fun w => (p w).trans (e x.1 w).symm)
  rw [r]
  exact isClosed_iInter fun w => isClosed_eq (by fun_prop) (by fun_prop)

#print axioms VacuumCorner.bounded
end VacuumCorner
