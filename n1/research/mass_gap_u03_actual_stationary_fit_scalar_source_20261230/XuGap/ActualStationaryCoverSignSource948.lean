import XuGap.ActualStationaryCoverTransportSource948
import XuGap.ActualStationaryUnperiodizedDefect948

/-! Exact original free product cancellation on the true common
lift algebra. This identifies the already bounded cover defect as
the actual sign-source square minus the true unit. -/
noncomputable section
namespace XuGap.ActualStationaryCoverSignSource948
open scoped BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativePhysicalSignWeightedDefect XuGap.ActualNativePhysicalSignSize
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticSignedPaths
open XuGap.ActualStationaryCoverGenericGroup948
open XuGap.ActualStationaryUnperiodizedDefect948 XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverTransportSource948 XuGap.ActualStationaryCoverPowers948
variable {n:ℕ} [NeZero n]

def coverSign (k:ℕ) (A:Config n) (x:Site n) (r:Index):COp:=
  transported (QColor k) (physicalOrderTransport n (nativeU A)) x r

def coverUnit (x:Site n) (r:Index):COp:=oneCover x r

set_option maxRecDepth 4000 in
theorem actual_coverSign_bound (k:ℕ) (A:Config n):
    CoverBound coverWeight (coverSign k A) (nativeMoment 0):=
  transported_bound (L:=Index) (A:=COp) coverWeight coverWeight_ge (QColor k)
    (physicalOrderTransport n (nativeU A)) (physicalOrderTransport_norm n _ (native_norm A))
    (nativeMoment 0) (QColor_m0_summable k) (QColor_m0_bound k)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem actual_cover_square_defect (k:ℕ) (A:Config n) (x:Site n) (d:Index):
    coverMul (torusShift n) (coverSign k A) (coverSign k A) x d-coverUnit x d=
      coverDefect k A x d:=
  transported_square_defect (L:=Index) (A:=COp) (torusShift n) (QColor k)
    (physicalOrderTransport n (nativeU A)) (physicalOrderTransport_norm n _ (native_norm A))
    (physicalOrderTransport_zero n _) (QColor_summable k) (QColor_convolution k)
    (physicalOrderTransport_commute n _ k) x d

end XuGap.ActualStationaryCoverSignSource948
end
#print axioms XuGap.ActualStationaryCoverSignSource948.actual_coverSign_bound
#print axioms XuGap.ActualStationaryCoverSignSource948.actual_cover_square_defect
