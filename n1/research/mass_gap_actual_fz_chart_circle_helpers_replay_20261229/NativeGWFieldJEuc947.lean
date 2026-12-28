import XuGap.NativeGWFieldJTwice947
import XuGap.NativeGWActualAntiunitary947
import XuGap.NativeActualEucFieldCore947
namespace XuGap.NativeGWFieldAntiunitary947
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.NativeReflectedGrid947 XuGap.ActualNativeColorReality XuGap.ActualNativeQColor
open XuGap.NativePairSiteGram947
open XuGap.NativeGWActualKernelReality947 XuGap.NativeActualEucFieldCore947 XuGap.NativeActualFieldFlatten947
open XuGap.NativeGWMatrixProjection947 XuGap.NativeGWActualAntiunitary947
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeOccupiedComparison
open XuGap.ActualNativeBandSpinReality XuGap.MagneticSpin947

theorem nativeJ_field {n:ℕ} [NeZero n] (v:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):
    nativeJ (fieldHilbertEuc n v)=fieldHilbertEuc n (fieldJ v):=by
  ext i
  change rawJ (flattenField (fun x=>v x)) i=(colorJ (v i.1)) i.2.1 i.2.2
  rw [colorJ_apply,spinJ_entry]
  rfl

end
end XuGap.NativeGWFieldAntiunitary947
#print axioms XuGap.NativeGWFieldAntiunitary947.nativeJ_field
