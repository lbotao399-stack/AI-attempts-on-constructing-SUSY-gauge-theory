import ActualPortNativeProperMirrorSpinTable432
import ActualPortTargetMirrorPairing432
/-! Exact proper time-plane turn and literal target mirror semilinear
spin relation. A sign is retained, not absorbed into a field
normalization. Both ordinary and heat comparisons must use it. -/
namespace Paper
open YM YM.CF YM.CF.Scroll Matrix
open scoped Matrix.Norms.L2Operator BigOperators
noncomputable section
set_option maxHeartbeats 700000

theorem actualPortNativeProperMirrorSpinAnti432:
    actualPortTargetMirrorSpin432*cc (actualPortNativePiTurnSpin432 (0:Axis) timeAxis).val=
      -((actualPortNativePiTurnSpin432 (0:Axis) timeAxis).val*actualPortTargetMirrorSpin432):=by
  rw [actualPortNativeProperMirrorSpinTable432,actualPortTargetMirrorSpinTable432]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,cc,Fin.sum_univ_four]

end
end Paper
#print axioms Paper.actualPortNativeProperMirrorSpinAnti432
