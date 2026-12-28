import XuGap.ExteriorNumber
import XuGap.ProjectorTrace

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Trace of the zero-height atom on actual gauge support

No loss of a factor of two at the packed Majorana columns.
-/

open scoped ComplexOrder

variable (r : XuGap.ActualU1FiniteRegulator) {U : r.gaugeConfig} (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem kernel_zero_projection : ZeroProjection (singularGram U) (atom U 0) := by
  simpa only [IsFibre,Complex.ofReal_zero,zero_smul,sub_zero] using atom_fibre ha 0

theorem gram_zero_test (v : Test r.slots) :
    singularGram U *ᵥ v = 0 ↔ r.actualD U *ᵥ v = 0 := by
  rw [← singular_left ha,FixedRegulator.actualD,massive_zero]
  exact Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _

theorem kernel_is_projection :
    LinearMap.IsProj (LinearMap.ker (r.actualD U).mulVecLin) (atom U 0).mulVecLin := by
  constructor
  · intro v
    change r.actualD U *ᵥ (atom U 0 *ᵥ v) = 0
    rw [← gram_zero_test r ha,Matrix.mulVec_mulVec,(kernel_zero_projection r ha).right,
      Matrix.zero_mulVec]
  · intro v hv
    obtain ⟨G,h,g⟩ := (kernel_zero_projection r ha).witness
    have e := (gram_zero_test r ha v).mpr hv
    have a : (1 - atom U 0) *ᵥ v = 0 := by
      rw [h,g,← Matrix.mulVec_mulVec,e,Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at a
    exact a.symm

theorem kernel_trace : (atom U 0).trace = (modeCount r U : ℂ) := by
  rw [← trace_matrix]
  exact (kernel_is_projection r ha).trace

theorem kernel_column (i : r.slots) : r.actualD U *ᵥ (atom U 0).col i = 0 := by
  have h := (kernel_is_projection r ha).map_mem (unitRow i)
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,unitRow,
    Matrix.mulVec_single_one] at h
  exact h

#print axioms XuGap.OriginalMeasure.Occupied.kernel_zero_projection
#print axioms XuGap.OriginalMeasure.Occupied.gram_zero_test
#print axioms XuGap.OriginalMeasure.Occupied.kernel_is_projection
#print axioms XuGap.OriginalMeasure.Occupied.kernel_trace
#print axioms XuGap.OriginalMeasure.Occupied.kernel_column

end XuGap.OriginalMeasure.Occupied
