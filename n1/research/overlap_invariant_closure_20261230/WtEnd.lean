import WtEntries
import WtEndgame
import WtImage
import WtUniqueness
import WtFull
import WtWeak
import WtUpper

/-!
# Coincidence of the weak and strong closures with the relative commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


theorem finite_orbit (s : Seed T) (a : Graded T) {z : T.H →L[ℂ] T.H}
    (k : Corner T z) : SOT T (proj T) z := by
  apply approximate
  intro n x
  letI := tuple_complete T.H n
  letI := has_projection T x
  exact in_orbit s a k x (entries s a x)

theorem closure_exact : ClosureClaim := by
  intro T s a E p z
  rw [proj_unique p]
  have f := fun k : Corner T z => finite_orbit s a k
  have u := fun h : WOT T (proj T) z => upper s a (canonical T) h
  exact ⟨⟨fun k => weak_of_strong (f k),u⟩,⟨f,fun h => u (weak_of_strong h)⟩⟩

theorem image_exact : RangeClaim := range_of_closure closure_exact

#print axioms InvariantClosure.finite_orbit
#print axioms InvariantClosure.closure_exact
#print axioms InvariantClosure.image_exact
end InvariantClosure
