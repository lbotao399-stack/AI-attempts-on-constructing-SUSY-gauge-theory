import VcStatements
import VcProjection
import AmEnd

/-!
# Recover the weak commutant form from pointwise commutation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem from_commute (h : ∀ v : T.H, Fixed T (z v)) (l : ∀ v : T.H, Fixed T (z.adjoint v))
    (g : ∀ A ∈ localPoly T, ∀ v : T.H,
        z (proj T (A (proj T v))) = (proj T (A (proj T (z v))) : T.H)) :
    Corner T z := by
  refine ⟨h,l,?_⟩
  intro A p D _ e v w hv hw
  have m := g A p (v : T.H)
  rw [show proj T (v : T.H) = v from Subtype.ext (self hv)] at m
  have q (x : T.H) : z (proj T x : T.H) = z x := by
    apply ext_inner_left ℂ
    intro u
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,
      test_proj (l u)]
  rw [q] at m
  rw [m,test_proj hw,e,self (h _)]

#print axioms VacuumCorner.from_commute
end VacuumCorner
