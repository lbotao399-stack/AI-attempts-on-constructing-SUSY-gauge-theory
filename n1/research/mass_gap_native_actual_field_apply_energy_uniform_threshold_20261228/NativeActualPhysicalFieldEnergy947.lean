import XuGap.NativeActualBandFieldApply947
namespace XuGap.NativeActualPhysicalFieldEnergy947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix
open XuGap.NativeActualFieldFlatten947 XuGap.NativeActualBandFieldApply947
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedTransportedBand947
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativePhysicalSignPath XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight XuGap.ActualMagneticSignedPaths

def matrixFieldApply {n:ℕ} [NeZero n]
    (A:Matrix (FullIndex n) (FullIndex n) ℂ) (v : ActualNativeTorusWeight.Site n → ActualNativeQColor.SC):Grid n→FieldSC:=
  unflattenField (A.mulVec (flattenField v))

theorem flattenField_sub {n:ℕ} (u v:Grid n→FieldSC):
    flattenField (fun x=>u x-v x)=fun a=>flattenField u a-flattenField v a:=by
  funext a
  rcases a with ⟨x,i,j⟩
  rfl

theorem matrixFieldApply_flatten {n:ℕ} [NeZero n]
    (A:Matrix (FullIndex n) (FullIndex n) ℂ) (v : ActualNativeTorusWeight.Site n → ActualNativeQColor.SC):
    flattenField (matrixFieldApply A v)=A.mulVec (flattenField v):=
  unflattenField_inverse _

/-- True field comparison in raw ℓ² units after switching from
flattened actual native matrix. The physical Band is exactly the full
original signed path Haar stencil, not an independent spin matrix.
No mesh volume or color normalization changes the given error. -/
theorem physical_field_energy_from_matrix (n:ℕ) [NeZero n] (k:ℕ)
    (U : ActualNativeTorusWeight.Site n → ActualMagneticSignedPaths.Step → ActualNativePhysicalSignPath.ColorMat) (hU:∀ x a,‖(colorLift (U x a):FieldOp)‖≤1)
    (A:Matrix (FullIndex n) (FullIndex n) ℂ) (v : ActualNativeTorusWeight.Site n → ActualNativeQColor.SC) (E:ℝ)
    (hE:∑ i:FullIndex n,‖(A-bandMatrix n k U).mulVec (flattenField v) i‖^2≤
      E^2*∑ i:FullIndex n,‖flattenField v i‖^2):
    ∑ x:Grid n,‖matrixFieldApply A v x-nativeTransportedApply k (fun r y=>matrixOrderTransport n U y r) v x‖^2≤
      E^2*∑ x:Grid n,‖v x‖^2:=by
  let Kfield:=fun x:Grid n=>nativeTransportedApply k (fun r y=>matrixOrderTransport n U y r) v x
  let error:=fun x:Grid n=>matrixFieldApply A v x-Kfield x
  have he:flattenField error=(A-bandMatrix n k U).mulVec (flattenField v):=by
    unfold error
    rw [flattenField_sub,matrixFieldApply_flatten,←nativeBandMatrix_field_apply n k U hU v]
    funext a
    exact congrArg (fun w:FullIndex n→ℂ=>w a)
      (Matrix.sub_mulVec A (bandMatrix n k U) (flattenField v)).symm
  change ∑ x:Grid n,‖error x‖^2≤E^2*∑ x:Grid n,‖v x‖^2
  rw [←flattenField_mass error,he,←flattenField_mass v]
  exact hE

end
end XuGap.NativeActualPhysicalFieldEnergy947
#print axioms XuGap.NativeActualPhysicalFieldEnergy947.flattenField_sub
#print axioms XuGap.NativeActualPhysicalFieldEnergy947.matrixFieldApply_flatten
#print axioms XuGap.NativeActualPhysicalFieldEnergy947.physical_field_energy_from_matrix
