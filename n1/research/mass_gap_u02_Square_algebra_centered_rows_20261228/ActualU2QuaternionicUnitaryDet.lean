import XuGap.ActualU2QuaternionicMatrixAlgebra
namespace XuGap.ActualU2QuaternionicUnitaryDet
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2QuaternionicMatrixAlgebra ActualU2PairPfStandard ActualU2PairPfExact ActualU2PfaffianCongruence
open ActualFiniteSU2OverlapU01
variable {r:ℕ}
theorem qmap_involutive (A:QMat r): (A.map star).map star=A := by ext i j; exact star_star _
theorem quaternion_unitary_symplectic (A:QMat r) (h:qTransform A=A) (hu:Aᴴ*A=1):
    Aᵀ*Jstd r*A=Jstd r := by
  have hh:=congrArg (fun B:QMat r=>B.map (starRingEnd ℂ)) (quaternion_relation A h)
  simp only [Matrix.map_mul] at hh
  change A.map star*(Jstd r).map star=(Jstd r).map star*(A.map star).map star at hh
  rw [Jstd_real,qmap_involutive] at hh
  have hbar:=congrArg (fun B:QMat r=>B.map (starRingEnd ℂ)) hu
  simp only [Matrix.map_mul] at hbar
  have ht:(Aᴴ).map (starRingEnd ℂ)=Aᵀ := by ext i j; simp
  have ho:(1:QMat r).map (starRingEnd ℂ)=1 := by ext i j; simp [Matrix.one_apply]
  rw [ht,ho] at hbar
  change Aᵀ*(A.map star)=1 at hbar
  rw [mul_assoc,←hh,←mul_assoc,hbar,one_mul]
theorem quaternion_unitary_det_one (A:QMat r) (h:qTransform A=A) (hu:Aᴴ*A=1):A.det=1 := by
  let e:PairIndex r≃Fin (r*2):=finProdFinEquiv
  let X:=Matrix.reindex e e A
  let Jf:=Matrix.reindex e e (Jstd r)
  have hJ:pfaffianOrdered (r*2) Jf=1 := by
    change pfaffianOrdered (r*2) (Matrix.reindex e e (pairMatrix (fun _=>1)))=1
    rw [standard_pf_exact]
    simp
  have hs:Xᵀ*Jf*X=Jf := by
    change ((Aᵀ).submatrix e.symm e.symm)*((Jstd r).submatrix e.symm e.symm)*(A.submatrix e.symm e.symm)=_
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,quaternion_unitary_symplectic A h hu]
    rfl
  have hh:=actual_ordered_pf_congr r Jf X
  rw [hs,hJ,mul_one] at hh
  rw [←Matrix.det_reindex_self e A]
  exact hh.symm
#print axioms qmap_involutive
#print axioms quaternion_unitary_symplectic
#print axioms quaternion_unitary_det_one
end
end XuGap.ActualU2QuaternionicUnitaryDet
