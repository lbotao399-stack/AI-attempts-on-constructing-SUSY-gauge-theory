import XuGap.ActualStationaryReflectedKernelEntries948
import XuGap.ActualStationaryReflectedEndpoint948
import XuGap.ActualStationaryReflectedPositive948

/-! Exact curved periodic source: physicalRaw=negative pull of
literal native signSource is the ORIGINAL positive-band Fourier
kernel in physical spin/site coordinates, with the actual same
24 ordered gauge paths and all lifted winding labels. -/
noncomputable section
namespace XuGap.ActualStationaryPhysicalCurvedSign948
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
open UnitAddTorus
variable {n:ℕ} [NeZero n]

def originalOrderColor (A:Config n) (x:Site n) (r:Index):Matrix (Fin 3) (Fin 3) ℂ:=
  (1/24:ℂ) • ∑ σ:AxisOrder,originalColorPath A x (orderWord r σ)

def originalPhysicalKernel (k:ℕ) (A:Config n):Op n:=fun i j=>
  ∑' r:Index,if physicalEndpoint i.1 r=j.1 then
    mFourierCoeff (physicalHaar k i.2.1 j.2.1) r *
      originalOrderColor A i.1 r i.2.2 j.2.2 else 0

theorem reflected_curved_kernel (k:ℕ) (A:Config n):
    physicalRaw k A=originalPhysicalKernel k A:=by
  ext i j
  let x:=neutralSite n i.1
  let y:=neutralSite n j.1
  let a: CIndex :=(i.2.2,spinLabel i.2.1)
  let b: CIndex :=(j.2.2,spinLabel j.2.1)
  let f : Index → COp := fun r=>if torusShift n x r=y then
    QColor k r*physicalOrderTransport n (nativeU A) x r else 0
  have hf:Summable f:=by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun r=>norm_nonneg (f r))
      (fun r=>transportedKernel_term_norm (torusShift n) (physicalOrderTransport n (nativeU A)) (QColor k)
        (physicalOrderTransport_norm n (nativeU A) (native_norm A)) x y r) (QColor_summable k)
  change -(spinPhase i.2.1*colorEntry (∑' r,f r) a b*star (spinPhase j.2.1))=_
  rw [colorEntry_tsum f hf,←tsum_mul_left,←tsum_mul_right,←tsum_neg]
  let e:Index≃Index:=⟨turnA,turnA,turnA_twice,turnA_twice⟩
  rw [←e.tsum_eq]
  unfold originalPhysicalKernel
  congr 1
  funext r
  change -(spinPhase i.2.1*colorEntry (f (turnA r)) a b*star (spinPhase j.2.1))=_
  have hIf:=physicalEndpoint_iff i.1 j.1 r
  by_cases hr:physicalEndpoint i.1 r=j.1
  · unfold f
    rw [if_pos (show torusShift n x (turnA r)=y from hIf.mpr hr),if_pos hr]
    rw [physicalOrderTransport_color,native_order_turn]
    unfold QColor
    rw [spin_color_entry,QOp_entry,actual_physical_coeff]
    unfold originalOrderColor a b
    ring
  · unfold f
    rw [if_neg (show ¬torusShift n x (turnA r)=y from fun e=>hr (hIf.mp e)),if_neg hr]
    simp [colorEntry]

end XuGap.ActualStationaryPhysicalCurvedSign948
end
#print axioms XuGap.ActualStationaryPhysicalCurvedSign948.reflected_curved_kernel
