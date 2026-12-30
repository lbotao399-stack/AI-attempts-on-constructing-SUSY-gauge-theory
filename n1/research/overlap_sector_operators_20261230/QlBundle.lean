import QlKernels
import QlTime
import QlReal

/-!
# The common nullspace of both closed charge rows is the full fixed space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem kernel : KernelClaim := by
  intro T s d n v
  refine ⟨null_fixed s d v,fun h x => ?_⟩
  apply Band.eq_of_smear T.U
  intro f
  rw [Band.smear_trans]
  let u : T.U.smooth := ⟨_,Band.smear_mem_smooth T.U f v⟩
  exact time_fixed u (null_momentum d n u (smear_zero s d v h f)) x

#print axioms ChargeLift.kernel
end ChargeLift
