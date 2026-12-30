import LoTurn
import LoDense
import LoPerfect
import LoAction

/-!
# Lorentz invariance and Poincaré symmetry of the lifted weak commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace LorentzCorner

theorem invariance : InvarianceClaim := by
  intro T ι E F p
  rw [proj_unique p]
  intro q v r A
  exact extend_fixed (F := fun i => F i 0) q.1 A (fun i => (turn (q.2 i)).2.2 A) v r

theorem criterion : Criterion := by
  intro T s a c
  exact ⟨⟨fun f v p => f v p axis,fun g v p => all_lorentz (g v p)⟩,
    ⟨symmetry s c,converse s a⟩⟩

theorem lift : LiftClaim := by
  intro T ι E F s c p q z B h
  exact symmetry s c (invariance p q) B h.1

#print axioms LorentzCorner.invariance
#print axioms LorentzCorner.criterion
#print axioms LorentzCorner.lift
end LorentzCorner
