import XuGap.ActualStationaryAPOriginalSite948
import XuGap.ActualStationaryAPNativeDefect948
import XuGap.ActualStationaryPhysicalCurvedSign948

/-! Same original curved AP kernel. Reflection of the absolute AP
chart incurs two actual endpoint cut phases, rather than an
unjustified global AP-to-periodic equivalence. -/
noncomputable section
namespace XuGap.ActualStationaryAPPhysicalKernel948
open scoped BigOperators Matrix
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op Site Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativePhysicalSignDefect XuGap.ActualNativeColorMatrix XuGap.ActualNativeQColor
open XuGap.ActualNativeBandSignConvolution XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeAxisOrder XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualMagneticTransportedConvolution
open XuGap.ActualStationaryReflectedBandWidth948 XuGap.ActualStationaryReflectedPath948
open XuGap.ActualStationaryReflectedEndpoint948 XuGap.ActualStationaryReflectedKernelEntries948
open XuGap.ActualStationaryPhysicalBandHaar948 XuGap.ActualStationaryReflectedPositive948
open XuGap.ActualStationaryAPOriginalSite948 XuGap.ActualStationaryAPNativeDefect948
open XuGap.ActualStationaryAPNativePath948 XuGap.ActualStationaryPhysicalCurvedSign948
open XuGap.ActualStationaryAPSpinCocycle948
open UnitAddTorus
variable {n:ℕ} [NeZero n]

def apPhysicalRaw (ap:Fin 4→Bool) (k:ℕ) (A:Config n):Op n:=fun i j=>
  star (originalCut ap i.1)*(-pullMatrix (apSignSource ap k A) i j)*originalCut ap j.1

def originalAPPhysicalKernel (ap:Fin 4→Bool) (k:ℕ) (A:Config n):Op n:=fun i j=>
  ∑' r:Index,if physicalEndpoint i.1 r=j.1 then
    originalAPSign ap i.1 r * (mFourierCoeff (physicalHaar k i.2.1 j.2.1) r *
      originalOrderColor A i.1 r i.2.2 j.2.2) else 0

theorem ap_reflected_curved_kernel (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    apPhysicalRaw ap k A=originalAPPhysicalKernel ap k A:=by
  ext i j
  let x:=neutralSite n i.1
  let y:=neutralSite n j.1
  let a: CIndex :=(i.2.2,spinLabel i.2.1)
  let b: CIndex :=(j.2.2,spinLabel j.2.1)
  let U:=apU ap (nativeU A)
  let f : Index → COp := fun r=>if torusShift n x r=y then
    QColor k r*physicalOrderTransport n U x r else 0
  have hf:Summable f:=by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun r=>norm_nonneg (f r))
      (fun r=>transportedKernel_term_norm (torusShift n) (physicalOrderTransport n U) (QColor k)
        (physicalOrderTransport_norm n U (apU_norm ap _ (native_norm A))) x y r) (QColor_summable k)
  change star (originalCut ap i.1)*(-(spinPhase i.2.1*colorEntry (∑' r,f r) a b*star (spinPhase j.2.1)))*originalCut ap j.1=_
  rw [colorEntry_tsum f hf,←tsum_mul_left,←tsum_mul_right,←tsum_neg,←tsum_mul_left,←tsum_mul_right]
  let e:Index≃Index:=⟨turnA,turnA,turnA_twice,turnA_twice⟩
  rw [←e.tsum_eq]
  unfold originalAPPhysicalKernel
  congr 1
  funext r
  change star (originalCut ap i.1)*(-(spinPhase i.2.1*colorEntry (f (turnA r)) a b*star (spinPhase j.2.1)))*originalCut ap j.1=_
  have hIf:=physicalEndpoint_iff i.1 j.1 r
  by_cases hr:physicalEndpoint i.1 r=j.1
  · unfold f U
    rw [if_pos (show torusShift n x (turnA r)=y from hIf.mpr hr),if_pos hr]
    rw [ap_physical_order,mul_smul_comm]
    change _ = _
    rw [show colorEntry (apSign ap x (turnA r) • (QColor k (turnA r)*physicalOrderTransport n (nativeU A) x (turnA r))) a b=
      apSign ap x (turnA r)*colorEntry (QColor k (turnA r)*physicalOrderTransport n (nativeU A) x (turnA r)) a b from (entryRead a b).map_smul _ _]
    rw [physicalOrderTransport_color,native_order_turn]
    unfold QColor
    rw [spin_color_entry,QOp_entry,actual_physical_coeff]
    unfold originalOrderColor a b x
    rw [native_original_ap_sign,hr,original_cut_real,original_cut_real]
    have hi:originalCut ap i.1^2=1:=by simpa [pow_two] using original_cut_sq ap i.1
    have hj:originalCut ap j.1^2=1:=by simpa [pow_two] using original_cut_sq ap j.1
    ring_nf
    rw [hi,hj]
    all_goals ring
  · unfold f
    rw [if_neg (show ¬torusShift n x (turnA r)=y from fun e=>hr (hIf.mp e)),if_neg hr]
    simp [colorEntry]

end XuGap.ActualStationaryAPPhysicalKernel948
end
#print axioms XuGap.ActualStationaryAPPhysicalKernel948.ap_reflected_curved_kernel
