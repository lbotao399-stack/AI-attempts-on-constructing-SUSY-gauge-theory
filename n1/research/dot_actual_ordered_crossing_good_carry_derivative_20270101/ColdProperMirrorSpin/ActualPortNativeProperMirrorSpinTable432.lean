import ActualPortNativeProperShape432
/-! Exact proper time-plane turn and literal target mirror semilinear
spin relation. A sign is retained, not absorbed into a field
normalization. Both ordinary and heat comparisons must use it. -/
namespace Paper
open YM YM.CF YM.CF.Scroll Matrix
open scoped Matrix.Norms.L2Operator BigOperators
noncomputable section
set_option maxHeartbeats 700000

theorem actualPortNativeProperMirrorSpinTable432:
    (actualPortNativePiTurnSpin432 (0:Axis) timeAxis).val=
      !![0,-Complex.I,0,0;-Complex.I,0,0,0;0,0,0,Complex.I;0,0,Complex.I,0]:=by
  ext i j
  change (YM.CF.Mir.pin (3:Axis)*YM.CF.Mir.pin (0:Axis)) i j=_
  fin_cases i <;> fin_cases j <;>
    simp [YM.CF.Mir.pin,gammaOp,grading,Matrix.mul_apply,Fin.sum_univ_four]

end
end Paper
#print axioms Paper.actualPortNativeProperMirrorSpinTable432
