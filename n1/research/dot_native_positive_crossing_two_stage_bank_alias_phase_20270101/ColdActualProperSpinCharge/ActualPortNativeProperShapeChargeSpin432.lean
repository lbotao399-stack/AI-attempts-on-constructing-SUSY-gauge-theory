import ActualPortNativeProperSpinJGrading432
import ActualPortNativeChiralCharge432
/-! Actual proper spin part preserves the real target charge form
spinJ*grading using original JetS.justice and proper grading.
This is the charge needed by ordinary and heat Grassmann weights,
not the opposite chirality sign of a single mirror. -/
namespace Paper
open YM YM.CF YM.CF.Scroll YM.CF.Fock Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 550000

theorem actualPortNativeProperSpinCharge432(s:YM.Signed)(S:UNI SpinIdx)(h:JetS s false false S):
    S.val*actualPortTargetChargeLight432*S.valᵀ=actualPortTargetChargeLight432:=by
  rw [actualPortTargetChargeGrading432]
  exact actualPortNativeProperSpinJGrading432 s S h

end
end Paper
#print axioms Paper.actualPortNativeProperSpinCharge432
