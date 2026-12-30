import PairObserver.Fine
import SeaSpectrum

/-! The resolution is indexed by distinct actual heights. Include the full zero space when it is present. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure

abbrev Bands (U : Config n) := ↥(heights U)

def native (U : Config n) : Resolution (Slot n) (Bands U) where
  P i := heightProjection U i.val
  self i := energyMask_selfadjoint U _
  proj i := energyMask_idempotent U _
  apart i j e := projector_disjoint U (heights_nonneg U i.property)
    (heights_nonneg U j.property) (fun z => e (Subtype.ext z))
  whole := by
    have h := all_projectors U
    rw [Finset.sum_subtype (heights U) (p := fun a => a ∈ heights U)
      (fun _ => Iff.rfl) (heightProjection U)] at h
    exact h

def level (U : Config n) (i : Bands U) := i.val

theorem fine_height (U : Config n) (i : Bands U) : 0 ≤ level U i :=
  heights_nonneg U i.property

theorem actual_kinetic (U : Config n) (x : vec (Slot n)) (i : Bands U) :
    ‖act (overlap U) (act ((native U).P i) x)‖^2 =
      level U i ^ 2 * ‖act ((native U).P i) x‖^2 :=
  height_energy_eq _ _

#print axioms PairObserver.Bands
#print axioms PairObserver.native
#print axioms PairObserver.level
#print axioms PairObserver.fine_height
#print axioms PairObserver.actual_kinetic

end PairObserver
end
