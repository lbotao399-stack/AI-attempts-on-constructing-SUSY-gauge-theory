import XuGap.NativeActualEucCoords947
namespace XuGap.NativeActualEucFieldCore947
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix
open XuGap.NativeActualFieldFlatten947
open XuGap.NativeReflectedGrid947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift

def fieldEucEquiv (n:ℕ) [NeZero n]: (Grid n→ActualNativeQColor.SC) ≃ₗ[ℂ] EuclideanSpace ℂ (FullIndex n) where
  toFun:=fieldEuc
  invFun:=eucField
  left_inv:=fieldEuc_left
  right_inv:=fieldEuc_right
  map_add' u v:=by
    apply PiLp.ext
    intro a
    rfl
  map_smul' c u:=by
    apply PiLp.ext
    intro a
    rfl


end
end XuGap.NativeActualEucFieldCore947
#print axioms XuGap.NativeActualEucFieldCore947.fieldEucEquiv
