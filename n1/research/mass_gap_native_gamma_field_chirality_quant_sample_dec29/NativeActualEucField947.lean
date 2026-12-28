import XuGap.NativeActualEucFieldCore947
import XuGap.NativeActualPhysicalFieldEnergy947
namespace XuGap.NativeActualEucField947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix
open XuGap.NativeActualEucFieldCore947 XuGap.NativeActualFieldFlatten947 XuGap.NativeActualPhysicalFieldEnergy947 XuGap.NativeActualBandFieldApply947
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedTransportedBand947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths
open XuGap.ActualNativePhysicalSignPath

theorem fieldEuc_matrix {n:ℕ} [NeZero n] (A:Matrix (FullIndex n) (FullIndex n) ℂ)
    (v:Grid n→ActualNativeQColor.SC):
    Matrix.toEuclideanLin A (fieldEuc v)=fieldEuc (matrixFieldApply A v):=by
  unfold fieldEuc
  rw [Matrix.toEuclideanLin_apply_piLp_equiv_symm,matrixFieldApply_flatten]

theorem fieldEuc_band {n:ℕ} [NeZero n] (k:ℕ)
    (U : ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat) (hU:∀ x a,‖(colorLift (U x a):FieldOp)‖≤1)
    (v:Grid n→ActualNativeQColor.SC):
    Matrix.toEuclideanLin (bandMatrix n k U) (fieldEuc v)=
      fieldEuc (fun x=>nativeTransportedApply k (fun r y=>matrixOrderTransport n U y r) v x):=by
  rw [fieldEuc_matrix]
  unfold fieldEuc
  congr 1
  rw [matrixFieldApply_flatten, nativeBandMatrix_field_apply n k U hU v]

theorem fieldEuc_band_mass {n:ℕ} [NeZero n] (k:ℕ)
    (U : ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat) (hU:∀ x a,‖(colorLift (U x a):FieldOp)‖≤1)
    (v:Grid n→ActualNativeQColor.SC):
    ‖Matrix.toEuclideanLin (bandMatrix n k U) (fieldEuc v)‖^2=
      ∑ x:Grid n,‖nativeTransportedApply k (fun r y=>matrixOrderTransport n U y r) v x‖^2:=by
  rw [fieldEuc_band k U hU v,fieldEuc_mass]

end
end XuGap.NativeActualEucField947
#print axioms XuGap.NativeActualEucField947.fieldEuc_matrix
#print axioms XuGap.NativeActualEucField947.fieldEuc_band
#print axioms XuGap.NativeActualEucField947.fieldEuc_band_mass
