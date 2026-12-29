import VacuumChart
import VacuumFixed

/-!
# A translation invariant line has no remaining Lorentz phase
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

theorem open_cell (ht : Invariant T) (hu : UniqueLine T) (A : SL2) (ha : A.1 1 0 ≠ 0) :
    T.U.lor A T.Ω = T.Ω := by
  have f (z w y : ℂ) : T.U.lor (upper z * lower w * upper y) T.Ω = T.Ω := by
    rw [map_mul, map_mul]
    change T.U.lor (upper z) (T.U.lor (lower w) (T.U.lor (upper y) T.Ω)) = T.Ω
    rw [upper_fixed ht hu, lower_fixed ht hu, upper_fixed ht hu]
  rw [split A ha]
  exact f _ _ _

theorem vacuum_lor (ht : Invariant T) (hu : UniqueLine T) (A : SL2) :
    T.U.lor A T.Ω = T.Ω := by
  by_cases ha : A.1 1 0 = 0
  · have e := open_cell ht hu (lower 1 * A) (move_chart A ha)
    rw [map_mul] at e
    apply (T.U.lor (lower 1)).injective
    exact e.trans (lower_fixed ht hu 1).symm
  · exact open_cell ht hu A ha

#print axioms VacuumBalance.open_cell
#print axioms VacuumBalance.vacuum_lor
end VacuumBalance
