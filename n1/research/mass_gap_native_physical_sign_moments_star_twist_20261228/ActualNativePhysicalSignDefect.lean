import XuGap.ActualNativePhysicalSignPath
import XuGap.ActualMagneticTransportedConvolution
namespace XuGap.ActualNativePhysicalSignDefect
noncomputable section
open scoped BigOperators
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeQColor
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator
open XuGap.ActualMagneticTransportedConvolution XuGap.ActualNativeFinitePath XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeSpinColorLift

def nativeRate:ℝ:=globalWidth/4

def nativeMoment (m:ℕ):ℝ:=32*globalBound*(∑' z:ActualMagneticStripMoments.Displacement,
    (1+ActualMagneticStripMoments.length z)^m*Real.exp (-(globalWidth/2-globalWidth/4)*ActualMagneticStripMoments.length z))+1

theorem nativeRate_nonneg:0≤nativeRate:=by unfold nativeRate; linarith [globalWidth_pos]

theorem nativeMoment_nonneg (m:ℕ):0≤nativeMoment m:=by
  unfold nativeMoment
  have h:0≤(∑' z:ActualMagneticStripMoments.Displacement,
    (1+ActualMagneticStripMoments.length z)^m*Real.exp (-(globalWidth/2-globalWidth/4)*ActualMagneticStripMoments.length z)):=by
    apply tsum_nonneg
    intro z
    have hz:0≤ActualMagneticStripMoments.length z:=by unfold ActualMagneticStripMoments.length; positivity
    positivity
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) globalBound_nonneg) h) (by norm_num)

theorem QColor_m0_summable (k:ℕ):
    Summable (fun z:HIndex=>Real.exp (nativeRate*indexLength z)*‖QColor k z‖):=by
  simpa [nativeRate] using QColor_weighted_summable k 0

theorem QColor_m0_bound (k:ℕ):
    (∑' z:HIndex,Real.exp (nativeRate*indexLength z)*‖QColor k z‖)≤nativeMoment 0:=by
  simpa [nativeRate,nativeMoment] using QColor_weighted_uniform k 0

theorem QColor_m2_summable (k:ℕ):
    Summable (fun z:HIndex=>Real.exp (nativeRate*indexLength z)*‖QColor k z‖*(indexLength z)^2):=by
  apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun z=>?_) (QColor_weighted_summable k 2)
  have hz:0 ≤ indexLength z:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hh:(indexLength z)^2≤(1+indexLength z)^2:=pow_le_pow_left₀ hz (by linarith) 2
  simpa only [nativeRate,mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right hh (show 0≤Real.exp ((globalWidth/4)*indexLength z)*‖QColor k z‖ by positivity)

theorem QColor_m2_bound (k:ℕ):
    (∑' z:HIndex,Real.exp (nativeRate*indexLength z)*‖QColor k z‖*(indexLength z)^2)≤nativeMoment 2:=by
  refine ((QColor_m2_summable k).tsum_le_tsum (fun z=>?_) (QColor_weighted_summable k 2)).trans
    (QColor_weighted_uniform k 2)
  have hz:0 ≤ indexLength z:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  have hh:(indexLength z)^2≤(1+indexLength z)^2:=pow_le_pow_left₀ hz (by linarith) 2
  simpa only [nativeRate,mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right hh (show 0≤Real.exp ((globalWidth/4)*indexLength z)*‖QColor k z‖ by positivity)

def physicalSignKernel (n:ℕ) [NeZero n] (k:ℕ) (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (x y:ActualNativeTorusWeight.Site n):COp:=
  transportedKernel (torusShift n) (physicalOrderTransport n U) (QColor k) x y

end
end XuGap.ActualNativePhysicalSignDefect
#print axioms XuGap.ActualNativePhysicalSignDefect.nativeRate_nonneg
#print axioms XuGap.ActualNativePhysicalSignDefect.nativeMoment_nonneg
#print axioms XuGap.ActualNativePhysicalSignDefect.QColor_m0_summable
#print axioms XuGap.ActualNativePhysicalSignDefect.QColor_m0_bound
#print axioms XuGap.ActualNativePhysicalSignDefect.QColor_m2_summable
#print axioms XuGap.ActualNativePhysicalSignDefect.QColor_m2_bound
