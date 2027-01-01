import TargetDistinctPairContacts.Gaussian
import TargetDistinctPairContacts.Real

/-! The square identity includes t = 0 by continuity. The denominator is the fixed charge integral. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
open TargetLocalPairMass
theorem square_off (D : FieldOp N) (a : Dᵀ * onSpin chargeConj = onSpin chargeConj * D)
    (l : List (Slot N)) (hl : l.Nodup) {t : ℝ} (ht : t ≠ 0) :
    cofactor D (word l t) ^ 2 = det (switched D l t) := by
  have b : (D + slotMass (switches l (-t⁻¹)))ᵀ * onSpin chargeConj =
      onSpin chargeConj * (D + slotMass (switches l (-t⁻¹))) := by
    rw [transpose_add,slot_diag,add_mul,mul_add,a,slot_charge]
  rw [marked_read D l hl a ht, mul_pow, oriented_square b, factor D l t ht,
    Matrix.det_mul,gate_det l hl]

theorem square (D : FieldOp N) (a : Dᵀ * onSpin chargeConj = onSpin chargeConj * D)
    (l : List (Slot N)) (hl : l.Nodup) (t : ℝ) :
    cofactor D (word l t) ^ 2 = det (switched D l t) := by
  by_cases e : t = 0
  · subst t
    have f : Continuous (fun u => cofactor D (word l u) ^ 2) := (cofactor_cont D l).pow 2
    apply tendsto_nhds_unique_of_eventuallyEq
      (f.continuousWithinAt (s := Set.Ioi 0) (x := 0))
      ((switched_cont D l).continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact square_off D a l hl (ne_of_gt hu)
  · exact square_off D a l hl e

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.square_off
#print axioms TargetDistinctPairContacts.square
