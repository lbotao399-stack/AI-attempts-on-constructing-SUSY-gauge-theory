import XuGap.ActualNativeBandOperatorMoments
import XuGap.ActualNativeQColor
namespace XuGap.NativeColorBandMoments947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.ActualNativeSpinColorLift XuGap.ActualNativeBandKernel
open XuGap.ActualNativeBandOperatorMoments XuGap.ActualNativeBandHaar
open XuGap.ActualNativeGlobalBand XuGap.ActualNativeGlobalOperator XuGap.ActualNativeHaarWeights
open XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeQColor (spinLiftCLM spinLiftCLM_apply)

abbrev SC:=SpinColor Spin
abbrev SOp:=Spin→L[ℂ]Spin
abbrev COp:=SC→L[ℂ]SC

def KColor (k:ℕ) (r:Index):COp:=spinLift (KOp k r)

theorem KColor_norm (k:ℕ) (r:Index):‖KColor k r‖ ≤ ‖KOp k r‖:=spinLift_norm _

theorem KColor_summable (k:ℕ):Summable (KColor k):=by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (KColor_norm k) (KOp_summable k)

theorem KColor_zero (k:ℕ):(∑' r:Index,KColor k r)=0:=by
  have hs:HasSum (KOp k) 0:=by
    rw [←KOp_zero k]
    exact (Summable.of_norm (KOp_summable k)).hasSum
  have h:=spinLiftCLM.hasSum hs
  have h0:spinLiftCLM (0:SOp)=0:=spinLiftCLM.map_zero
  rw [h0] at h
  exact h.tsum_eq

theorem realSlash_single (i:Fin 4):realSlash (Pi.single i 1 : Fin 4 → ℝ)=gammaCLM i:=by
  unfold realSlash
  rw [Finset.sum_eq_single i]
  · have hi:(Pi.single i 1 : Fin 4 → ℝ) i=1:=by simp [Pi.single_apply]
    rw [hi,Complex.ofReal_one,one_smul]
  · intro j hj hji
    have hj0:(Pi.single i 1 : Fin 4 → ℝ) j=0:=by simp [Pi.single_apply,hji]
    rw [hj0,Complex.ofReal_zero]
    exact zero_smul ℂ (gammaCLM j)
  · simp

theorem firstSpin_summable (k:ℕ) (i:Fin 4):
    Summable (fun r:Index=>(r i:ℂ) • KOp k r):=by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun r=>?_) (KOp_first_summable k i)
  simpa only [Complex.norm_intCast,Int.cast_abs] using norm_smul_le (r i:ℂ) (KOp k r)

theorem KColor_first_hasSum (k:ℕ) (i:Fin 4):
    HasSum (fun r:Index=>(r i:ℂ) • KColor k r) ((1/2:ℂ) • spinLift (gammaCLM i)):=by
  have hs:HasSum (fun r:Index=>(r i:ℂ) • KOp k r) ((1/2:ℂ) • gammaCLM i):=by
    rw [←realSlash_single i,←KOp_first k i]
    exact (firstSpin_summable k i).hasSum
  have h:=spinLiftCLM.hasSum hs
  simpa only [Function.comp_def,map_smul,spinLiftCLM_apply,KColor] using h

theorem KColor_first (k:ℕ) (i:Fin 4):
    (∑' r:Index,(r i:ℂ) • KColor k r)=(1/2:ℂ) • spinLift (gammaCLM i):=(KColor_first_hasSum k i).tsum_eq

end
end XuGap.NativeColorBandMoments947
#print axioms XuGap.NativeColorBandMoments947.KColor_norm
#print axioms XuGap.NativeColorBandMoments947.KColor_summable
#print axioms XuGap.NativeColorBandMoments947.KColor_zero
#print axioms XuGap.NativeColorBandMoments947.realSlash_single
#print axioms XuGap.NativeColorBandMoments947.firstSpin_summable
#print axioms XuGap.NativeColorBandMoments947.KColor_first_hasSum
#print axioms XuGap.NativeColorBandMoments947.KColor_first
