import XuGap.ActualNativePhysicalSignDefect
import XuGap.ActualNativeBandSignConvolution
namespace XuGap.ActualNativePhysicalSignComparator
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open scoped BigOperators
open XuGap.ActualNativeBandSignConvolution XuGap.ActualNativeBandOperatorMoments XuGap.ActualNativeBandKernel
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeBandInvolution
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths
open XuGap.ActualMagneticTransportedConvolution

def gammaColor:COp:=spinLift gamma5

def nativeKColor (k:ℕ) (r:HIndex):COp:=spinLift (KOp k r)

theorem nativeKColor_summable (k:ℕ):Summable (fun r:HIndex=>‖nativeKColor k r‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun _=>spinLift_norm _) (KOp_summable k)

theorem QColor_comparator (k:ℕ) (r:HIndex):
    QColor k r=gammaColor*((2:ℂ) • nativeKColor k r-(if r=0 then 1 else 0)):=by
  unfold QColor QOp gammaColor nativeKColor
  rw [spinLift_mul]
  congr 1
  change spinLiftCLM ((2:ℂ) • KOp k r-(if r=0 then 1 else 0))=
    (2:ℂ) • spinLiftCLM (KOp k r)-(if r=0 then 1 else 0)
  rw [map_sub,map_smul]
  by_cases h:r=0 <;> simp [h,spinLiftCLM_apply,spinLift_one,spinLift_zero]

def physicalBandKernel (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (x y:ActualNativeTorusWeight.Site n):COp:=
  transportedKernel (torusShift n) (physicalOrderTransport n U) (nativeKColor k) x y

theorem physicalSignKernel_comparator (n:ℕ) [NeZero n] (k:ℕ)
    (U:ActualNativeTorusWeight.Site n → Step → ColorMat)
    (hU:∀ x a,‖(colorLift (U x a):COp)‖≤1)
    (x y:ActualNativeTorusWeight.Site n):
    physicalSignKernel n k U x y=gammaColor*((2:ℂ) • physicalBandKernel n k U x y-
      (if x=y then 1 else 0)):=by
  let T:=physicalOrderTransport n U
  let f (r:HIndex):COp:=if torusShift n x r=y then nativeKColor k r*T x r else 0
  let d (r:HIndex):COp:=if r=0 then (if x=y then 1 else 0) else 0
  have hf:Summable f:=Summable.of_norm (Summable.of_nonneg_of_le
    (fun _=>norm_nonneg _) (transportedKernel_term_norm _ _ _ (physicalOrderTransport_norm n U hU) x y)
    (nativeKColor_summable k))
  have hd:Summable d:=by
    apply summable_of_ne_finset_zero (s:={0})
    intro r hr
    simp_all [d]
  have he (r:HIndex):
      (if torusShift n x r=y then QColor k r*T x r else 0)=
        gammaColor*((2:ℂ) • f r-d r):=by
    by_cases hr:r=0
    · subst r
      rw [QColor_comparator]
      simp [f,d,T,physicalOrderTransport_zero,torusShift_zero]
      split <;> simp_all
      apply ContinuousLinearMap.ext
      intro u
      simp only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,smul_zero,map_zero]
    · by_cases hxy:torusShift n x r=y
      · simp only [hxy,if_true,f,d,hr,if_false,QColor_comparator,sub_zero,mul_assoc]
        rw [smul_mul_assoc]
      · simp [f,d,hr,hxy]
        apply ContinuousLinearMap.ext
        intro u
        simp only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,smul_zero,map_zero]
  unfold physicalSignKernel physicalBandKernel transportedKernel
  change (∑' r:HIndex,if torusShift n x r=y then QColor k r*T x r else 0)=
    gammaColor*((2:ℂ) • (∑' r:HIndex,f r)-(if x=y then 1 else 0))
  simp_rw [he]
  have hsum:(∑' r:HIndex,d r)=(if x=y then 1 else 0):=by
    rw [tsum_eq_single 0]
    · simp [d]
    · intro r hr
      simp [d,hr]
  change (∑' r:HIndex,gammaColor*((2:ℂ) • f r-d r))=
    gammaColor*((2:ℂ) • (∑' r:HIndex,f r)-(if x=y then 1 else 0))
  rw [Summable.tsum_mul_left gammaColor ((Summable.const_smul (2:ℂ) hf).sub hd), (Summable.const_smul (2:ℂ) hf).tsum_sub hd,
    Summable.tsum_const_smul (2:ℂ) hf,hsum]

end
end XuGap.ActualNativePhysicalSignComparator
#print axioms XuGap.ActualNativePhysicalSignComparator.nativeKColor_summable
#print axioms XuGap.ActualNativePhysicalSignComparator.QColor_comparator
#print axioms XuGap.ActualNativePhysicalSignComparator.physicalSignKernel_comparator
