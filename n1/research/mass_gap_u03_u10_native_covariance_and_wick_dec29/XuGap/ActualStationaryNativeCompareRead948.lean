import NativeStep
import XuGap.ActualStationaryNativePhysicalQueries948
import XuGap.ActualStationaryOrderedCompareSource948

/-! Termwise physical original native comparison bound, not just grouped
displacement. Same nativeStep, all loops/curvature cap, same actual
matrixGridPath and physicalOrderTransport. -/
noncomputable section
namespace XuGap.ActualStationaryNativeCompareRead948
open scoped BigOperators Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Site)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeOrderAverage XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualStationaryNativePhysicalQueries948
open XuGap.ActualStationaryOrderedCompareSource948

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {n:ℕ} [NeZero n]

theorem native_compare_read (A:Config n) (x:FlatSite n) (r s:Index) (σ τ ν:AxisOrder):
    XuGap.ActualNativeSpinColorLift.colorLift (compareMatrix A x r s σ τ ν)=orderedCompare n (nativeStep A) x r s σ τ ν:=by
  unfold compareMatrix orderedCompare nativeStep
  rw [colorLift_sub,colorLift_mul]
  simp only [gridPath_colorLift]

end XuGap.ActualStationaryNativeCompareRead948
end
#print axioms XuGap.ActualStationaryNativeCompareRead948.native_compare_read
