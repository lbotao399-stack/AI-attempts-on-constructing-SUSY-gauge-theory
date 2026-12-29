import XuGap.ActualCommonLorentzAtom
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
noncomputable section
open Set MeasureTheory
namespace XuGap

/-- The proper physical position map has unit Jacobian. Absolute
determinant one suffices for the same original Lebesgue measure. -/
theorem actualLorentz_measurePreserving (g:Momentum≃ₗ[ℝ]Momentum)
    (hd:|LinearMap.det g.toLinearMap|=1):
    MeasurePreserving g volume volume:=by
  refine ⟨g.toContinuousLinearEquiv.continuous.measurable,?_⟩
  have hn : LinearMap.det g.toLinearMap ≠ 0:=by
    intro he
    rw [he,abs_zero] at hd
    norm_num at hd
  change Measure.map g.toLinearMap volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hd,inv_one,ENNReal.ofReal_one,one_smul]

#print axioms XuGap.actualLorentz_measurePreserving
end XuGap
