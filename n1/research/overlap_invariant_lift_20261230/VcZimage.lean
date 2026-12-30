import VcStatements
import VcProjection

/-!
# Acting on a compressed local vector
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

def act (k : Corner T z) (x : T.H) : T.U.smooth := ⟨z x,smooth_fixed (k.1 x)⟩

theorem move (k : Corner T z) (p : A ∈ localPoly T) (r : D ∈ localPoly T)
    (d : IsAdj A D) {u : T.U.smooth} (h : Fixed T u) :
    z (A u : T.H) = (proj T (A (act k u)) : T.H) := by
  apply fixed_eq (k.1 _) (fixed_proj _)
  intro w hw
  rw [test_proj hw]
  let v : T.U.smooth := ⟨w,smooth_fixed hw⟩
  exact (k.2.2 A p D r d u v h hw).trans (d (act k u) v).symm

theorem before (s : Seed T) (k : Corner T z) (p : A ∈ localPoly T) :
    z (A T.Ω : T.H) = (proj T (A (act k T.Ω)) : T.H) := by
  obtain ⟨D,r,d⟩ := dual s p
  exact move k p r d (u := T.Ω) s.vacuum_trans

#print axioms VacuumCorner.act
#print axioms VacuumCorner.move
#print axioms VacuumCorner.before
end VacuumCorner
