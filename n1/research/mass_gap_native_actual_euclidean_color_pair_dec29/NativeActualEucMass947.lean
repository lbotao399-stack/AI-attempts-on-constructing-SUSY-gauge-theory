import XuGap.NativeActualEucCoords947
namespace XuGap.NativeActualEucFieldCore947
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
open XuGap.NativeActualFieldFlatten947
open XuGap.NativeReflectedGrid947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift

theorem fieldEuc_mass {n:ℕ} [NeZero n] (v:Grid n→ActualNativeQColor.SC):
    ‖fieldEuc v‖^2=∑ x:Grid n,‖v x‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ a:FullIndex n,‖flattenField v a‖^2)=_
  exact flattenField_mass v


end
end XuGap.NativeActualEucFieldCore947
#print axioms XuGap.NativeActualEucFieldCore947.fieldEuc_mass
