import XuGap.ActualNativePhysicalSignDefect
namespace XuGap.ActualNativePhysicalSignWeightedDefect
noncomputable section
open scoped BigOperators
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativeQColor
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights XuGap.ActualNativeBandSignHaar
open XuGap.ActualMagneticTransportedConvolution XuGap.ActualNativeFinitePath XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativeSpinColorLift

/-- The actual Q symbol with the original all-axis path average on
the finite native torus. Only the local endpoint-compensated
physical transport norm and concatenation estimate enter. The latter is
obtained from local edge inverse and plaquette bounds by the exact original
all-order concatenation theorem.  -/
theorem physicalSignKernel_defect_fromConcat (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat) (δ:ℝ) (hδ:0≤δ)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (hconcat:∀ (x:ActualNativeTorusWeight.Site n) (r s:HIndex),
      ‖physicalOrderTransport n U x r*physicalOrderTransport n U (torusShift n x r) s-
        physicalOrderTransport n U x (r+s)‖≤(2*δ)*(indexLength r+indexLength s)^2):
    let B:=physicalSignKernel n k U
    let D (x y:ActualNativeTorusWeight.Site n):COp:=(∑ z:ActualNativeTorusWeight.Site n,B x z*B z y)-(if x=y then 1 else 0)
    (∀ x,∑ y:ActualNativeTorusWeight.Site n,torusWeight n nativeRate x y*‖D x y‖≤8*δ*nativeMoment 2*nativeMoment 0) ∧
    (∀ y,∑ x:ActualNativeTorusWeight.Site n,torusWeight n nativeRate x y*‖D x y‖≤8*δ*nativeMoment 2*nativeMoment 0):=by
  have hh:=transportedKernel_weighted_defect (torusShift n) (torusShift_zero n)
    (torusShift_add n) (physicalOrderTransport n U) (QColor k)
    (physicalOrderTransport_norm n U hU) (physicalOrderTransport_zero n U)
    (QColor_summable k) (physicalOrderTransport_commute n U k) (QColor_convolution k)
    (torusWeight n nativeRate) (torusWeight_ge n nativeRate nativeRate_nonneg)
    indexLength nativeRate (2*δ) (by positivity)
    (torusWeight_path n nativeRate nativeRate_nonneg)
    hconcat
    (QColor_m0_summable k) (QColor_m2_summable k)
  have hM:4*(2*δ)*(∑' z:HIndex,Real.exp (nativeRate*indexLength z)*‖QColor k z‖*(indexLength z)^2)*
      (∑' z:HIndex,Real.exp (nativeRate*indexLength z)*‖QColor k z‖)≤
      8*δ*nativeMoment 2*nativeMoment 0:=by
    have hm0:0≤(∑' z:HIndex,Real.exp (nativeRate*indexLength z)*‖QColor k z‖):=tsum_nonneg (fun _=>by positivity)
    have hm2:0≤nativeMoment 2:=nativeMoment_nonneg 2
    have hh:=mul_le_mul (QColor_m2_bound k) (QColor_m0_bound k) hm0 hm2
    have h:=mul_le_mul_of_nonneg_left hh (show 0≤8*δ by positivity)
    simpa only [←mul_assoc,show (4:ℝ)*2=8 by norm_num] using h
  dsimp only
  exact ⟨fun x=>(hh.1 x).trans hM,fun y=>(hh.2 y).trans hM⟩


end
end XuGap.ActualNativePhysicalSignWeightedDefect
#print axioms XuGap.ActualNativePhysicalSignWeightedDefect.physicalSignKernel_defect_fromConcat
