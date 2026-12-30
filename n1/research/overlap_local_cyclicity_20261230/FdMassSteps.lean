import FdMassClaim
import FdTraceCell

/-!
# The time derivative of a profile consumes one term of the integrated seminorm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem slice_pos (j : ℕ) (f : Test) : 0 ≤ sliceMass j f :=
  integral_nonneg (fun _ => tsum_nonneg (cell_nonnegative _ _))

theorem op_pos (j n : ℕ) (f : Test) : 0 ≤ operatorMass j n f :=
  Finset.sum_nonneg (fun _ _ => slice_pos _ _)

theorem op_zero (j : ℕ) (f : Test) : operatorMass j 0 f = sliceMass j f := by
  simp [operatorMass]

theorem op_step (j n : ℕ) (f : Test) : operatorMass j n f ≤ operatorMass j (n+1) f := by
  unfold operatorMass
  rw [Finset.sum_range_succ _ (n+1)]
  exact le_add_of_nonneg_right (slice_pos _ _)

theorem op_derivative (j n : ℕ) (f : Test) :
    operatorMass j n (dt 0 f) ≤ operatorMass j (n+1) f := by
  unfold operatorMass
  rw [Finset.sum_range_succ' _ (n+1)]
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  exact le_add_of_nonneg_right (slice_pos _ _)

#print axioms FieldReconstruction.slice_pos
#print axioms FieldReconstruction.op_pos
#print axioms FieldReconstruction.op_zero
#print axioms FieldReconstruction.op_step
#print axioms FieldReconstruction.op_derivative
end FieldReconstruction
