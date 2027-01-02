import Su2Iteration.Bilinear
import Su2Block.Operators

/-! The full regulated Ward law and finite axial change on the original exterior polynomial. Both retain the microscopic Jacobian on its own gauge configuration. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ExteriorAlgebra

def originalForm (n : ℕ) [NeZero n] (A : Op n) : Ket (Slot n) :=
  liftAlternating fun k => (alternatingWord (orderedMatrix A) k).compLinearMap (slotMap n)

theorem original_blade [NeZero n] (A : Op n) {k : ℕ} (f : Fin k → Test (Slot n)) :
    originalForm n A (blade f) = orderedWord (slotCount n) k (orderedMatrix A) (orderRows f) := by
  rw [originalForm,blade,liftAlternating_apply_ιMulti]
  rfl

variable (r : FixedRegulator) (U : r.gaugeConfig) (m : ℝ) (p : Bra r.slots)

theorem microscopic_ward (ha : gaugeDensity r.beta U ≠ 0) :
    fieldKet U m (variation (axialQ U) p + insertionMass U m * p) =
      (indexValue r U:ℂ) * fieldKet U m p := by
  rw [← actual_bilinear ha,trace_identity ha,bg_axial_index r U (physical_admitted ha)]

theorem microscopic_change (ha : gaugeDensity r.beta U ≠ 0) (c : ℂ) :
    originalForm r.geometry.n ((rotation U c)ᵀ * majoranaMatrix U m * rotation U c)
      (ExteriorAlgebra.map (rotation U c).vecMulLinear p) =
      fieldKet U m p * Complex.exp (c * (indexValue r U:ℂ)) := by
  apply blade_span p (fun q =>
    originalForm r.geometry.n ((rotation U c)ᵀ * majoranaMatrix U m * rotation U c)
      (ExteriorAlgebra.map (rotation U c).vecMulLinear q) =
      fieldKet U m q * Complex.exp (c * (indexValue r U:ℂ)))
  · intro k f
    rw [mapped_blade,original_blade,field_read,← bg_rotation_det r U (physical_admitted ha)]
    exact source_congruence _ _ (skew_majorana r.beta U m ha) f
  · intro z q h
    rw [map_smul,map_smul,h,map_smul,smul_mul_assoc]
  intro q s h g
  rw [map_add,map_add,h,g,map_add,add_mul]

theorem massless_change (ha : gaugeDensity r.beta U ≠ 0) (c : ℂ) :
    fieldKet U masslessTuning (ExteriorAlgebra.map (rotation U c).vecMulLinear p) =
      fieldKet U masslessTuning p * Complex.exp (c * (indexValue r U:ℂ)) := by
  have h := microscopic_change r U masslessTuning p ha c
  rw [bg_rotation_invariance U r.beta (physical_admitted ha)] at h
  exact h

end XuGap.Su2Construction.Block
end
