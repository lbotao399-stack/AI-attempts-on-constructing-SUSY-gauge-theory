import XuGap.ActualU2PairPfExact
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU2QuaternionicMatrixAlgebra
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2PairPfExact ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence
variable {r:ℕ}
abbrev QMat (r:ℕ):=Matrix (PairIndex r) (PairIndex r) ℂ
def Jstd (r:ℕ):QMat r:=pairMatrix (fun _=>1)
theorem Jstd_square : Jstd r*Jstd r= -(1:QMat r) := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases b <;> fin_cases d <;>
    simp [Jstd,pairMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply] <;> 
    (first | rfl | split_ifs <;> simp_all)
theorem Jstd_transpose : (Jstd r)ᵀ= -Jstd r := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases b <;> fin_cases d <;> by_cases h:a=c <;> simp [Jstd,pairMatrix,h,eq_comm]
theorem Jstd_real : (Jstd r).map star=Jstd r := by
  ext i j
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  fin_cases b <;> fin_cases d <;> by_cases h:a=c <;> simp [Jstd,pairMatrix,h]
theorem Jstd_adjoint : (Jstd r)ᴴ= -Jstd r := by
  change ((Jstd r).map star)ᵀ=_
  rw [Jstd_real,Jstd_transpose]
theorem Jstd_unitary_left : (Jstd r)ᴴ*Jstd r=1 := by
  rw [Jstd_adjoint,neg_mul,Jstd_square,neg_neg]
theorem Jstd_unitary_right : Jstd r*(Jstd r)ᴴ=1 := by
  rw [Jstd_adjoint,mul_neg,Jstd_square,neg_neg]
def qTransform (A:QMat r):QMat r := Jstd r*A.map star*(Jstd r)ᴴ
theorem qTransform_mul (A B:QMat r):qTransform (A*B)=qTransform A*qTransform B := by
  unfold qTransform
  have hm:(A*B).map star=A.map star*B.map star := by
    exact Matrix.map_mul (L:=A) (M:=B) (f:=starRingEnd ℂ)
  rw [hm]
  calc
    _ = Jstd r*A.map star*((Jstd r)ᴴ*Jstd r)*B.map star*(Jstd r)ᴴ := by rw [Jstd_unitary_left,mul_one]; noncomm_ring
    _ = _ := by noncomm_ring
theorem qTransform_star (A:QMat r):qTransform Aᴴ=(qTransform A)ᴴ := by
  unfold qTransform
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have h:(Aᴴ).map star=(A.map star)ᴴ := by ext i j; simp
  rw [h]
  exact mul_assoc _ _ _
theorem qTransform_one : qTransform (1:QMat r)=1 := by
  unfold qTransform
  have h:((1:QMat r).map star)=1 := by ext i j; simp [Matrix.one_apply]
  rw [h,mul_one,Jstd_unitary_right]
theorem qTransform_psd (A:QMat r) (h:A.PosSemidef):(qTransform A).PosSemidef := by
  unfold qTransform
  have ha:A.map star=Aᵀ := by
    calc
      _ = (Aᴴ)ᵀ := rfl
      _ = Aᵀ := by rw [h.isHermitian]
  rw [ha]
  exact h.transpose.mul_mul_conjTranspose_same (Jstd r)
theorem qTransform_sqrt (A:QMat r) (h:A.PosSemidef) (hq:qTransform A=A):
    qTransform h.sqrt=h.sqrt := by
  apply (qTransform_psd h.sqrt h.posSemidef_sqrt).eq_sqrt_of_sq_eq h
  rw [pow_two,←qTransform_mul,h.sqrt_mul_self,hq]
theorem quaternion_relation (A:QMat r) (h:qTransform A=A):A*Jstd r=Jstd r*A.map star := by
  calc
    _ = qTransform A*Jstd r := by rw [h]
    _ = _ := by unfold qTransform; rw [mul_assoc _ (Jstd r)ᴴ (Jstd r),Jstd_unitary_left,mul_one]
#print axioms Jstd_square
#print axioms Jstd_transpose
#print axioms Jstd_real
#print axioms Jstd_adjoint
#print axioms Jstd_unitary_left
#print axioms Jstd_unitary_right
#print axioms qTransform_mul
#print axioms qTransform_star
#print axioms qTransform_one
#print axioms qTransform_psd
#print axioms qTransform_sqrt
#print axioms quaternion_relation
end
end XuGap.ActualU2QuaternionicMatrixAlgebra
