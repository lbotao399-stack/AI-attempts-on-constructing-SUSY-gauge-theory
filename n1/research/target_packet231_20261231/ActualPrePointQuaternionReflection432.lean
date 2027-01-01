import ActualPrePointDirection432

/-! Exact target reflection and spin pair. This pins the operation
in PointLimit.star_rot independently of any finite lattice rotation
beyond right angles. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
noncomputable section

theorem actualQuaternionFlip (y : Space) :
    quaternion (flip y)=-(quaternion y)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternion,flip,Paper.pauli,Fin.sum_univ_three,
      Matrix.conjTranspose_apply] <;> ring

/-- If the target rotation pair turns y into z, reflecting
the transformed point gives the turned reflected point with
pair (conj B,conj A), exactly the target IsConj ordering. -/
theorem actualQuaternionReflectTurn (A B A' B' : SL2)
    (hA : IsConj B A') (hB : IsConj A B') (y z : Space)
    (h : quaternion z=A.val*quaternion y*B.valᵀ) :
    quaternion (flip z)=A'.val*quaternion (flip y)*B'.valᵀ := by
  rw [actualQuaternionFlip,actualQuaternionFlip,h,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
  change A'.val=B.val.map (starRingEnd ℂ) at hA
  change B'.val=A.val.map (starRingEnd ℂ) at hB
  rw [hA,hB]
  have hBT : (B.valᵀ)ᴴ=B.val.map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hAT : (A.val.map (starRingEnd ℂ))ᵀ=A.valᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [hBT,hAT]
  simp [mul_assoc]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuaternionFlip
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuaternionReflectTurn
