import XuGap.NativeActualFieldFlatten947
import XuGap.NativeTransportedFieldRegroup947
import XuGap.NativeActualWordTransportNorm947
import XuGap.ActualNativePhysicalSignComparator
namespace XuGap.NativeActualBandFieldApply947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix
open XuGap.NativeActualFieldFlatten947 XuGap.NativeActualWordTransportNorm947
open XuGap.NativeActualWordTransportReflection947
open XuGap.NativeReflectedTransportedBand947 XuGap.NativeReflectedGrid947
open XuGap.ActualNativePhysicalSignComparator XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeHaarWeights
open XuGap.ActualMagneticTransportedConvolution XuGap.ActualMagneticSignedPaths

abbrev FieldSC:=ActualNativeQColor.SC
abbrev FieldOp:=ActualNativeQColor.COp

/-- Exact finite field action of the original full transported Band.
Each lifted integer displacement is grouped once by its actual
finite endpoint. Absolute summability, not a finite Fourier truncation,
licenses interchanging the finite endpoint sum and true infinite
Haar coefficient sum. -/
theorem physicalBandField_apply (n:ℕ) [NeZero n] (k:ℕ)
    (U : ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat) (hU:∀ x a,‖(colorLift (U x a):FieldOp)‖≤1)
    (v : ActualNativeTorusWeight.Site n → ActualNativeQColor.SC) (x : ActualNativeTorusWeight.Site n):
    (∑ y:Grid n,physicalBandKernel n k U x y (v y))=
      nativeTransportedApply k (fun r y=>matrixOrderTransport n U y r) v x:=by
  have h:=NativeTransportedFieldRegroup947.transportedKernel_field_apply
    (E:=ActualNativeQColor.SC) (torusShift n) (physicalOrderTransport n U) (nativeKColor k)
    (physicalOrderTransport_norm n U hU) (nativeKColor_summable k) v x
  change (∑ y:Grid n,physicalBandKernel n k U x y (v y))=
    ∑' r:HIndex,nativeKColor k r (physicalOrderTransport n U x r (v (torusShift n x r))) at h
  rw [h]
  unfold nativeTransportedApply
  apply tsum_congr
  intro r
  rw [physicalOrderTransport_color]
  rfl

/-- Literal flattened native bandMatrix application equals the
same full actual signed-path nativeTransportedApply on the
physical spin-color field, in original raw ℓ² coordinates. -/
theorem nativeBandMatrix_field_apply (n:ℕ) [NeZero n] (k:ℕ)
    (U : ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat) (hU:∀ x a,‖(colorLift (U x a):FieldOp)‖≤1)
    (v : ActualNativeTorusWeight.Site n → ActualNativeQColor.SC):
    (bandMatrix n k U).mulVec (flattenField v)=
      flattenField (fun x=>nativeTransportedApply k (fun r y=>matrixOrderTransport n U y r) v x):=by
  funext a
  unfold bandMatrix
  rw [flatten_block_apply]
  have he:(fun x=>∑ y:Grid n,physicalBandKernel n k U x y (v y))=
      (fun x=>nativeTransportedApply k (fun r y=>matrixOrderTransport n U y r) v x):=
    funext (physicalBandField_apply n k U hU v)
  rw [he]

theorem actual_nativeBandMatrix_field_apply (n:ℕ) [NeZero n] (k:ℕ) (eps:ℝ)
    (base:NativePTransitions947.Vec→NativePTransitions947.U)
    (hb:∀ x,NativePSU2947.SU (base x)) (v : ActualNativeTorusWeight.Site n → ActualNativeQColor.SC):
    (bandMatrix n k (actualWordEdge n eps base)).mulVec (flattenField v)=
      flattenField (fun x=>nativeTransportedApply k (fun r y=>matrixOrderTransport n (actualWordEdge n eps base) y r) v x):=
  nativeBandMatrix_field_apply n k (actualWordEdge n eps base) (actualWordEdge_norm n eps base hb) v

end
end XuGap.NativeActualBandFieldApply947
#print axioms XuGap.NativeActualBandFieldApply947.physicalBandField_apply
#print axioms XuGap.NativeActualBandFieldApply947.nativeBandMatrix_field_apply
#print axioms XuGap.NativeActualBandFieldApply947.actual_nativeBandMatrix_field_apply
