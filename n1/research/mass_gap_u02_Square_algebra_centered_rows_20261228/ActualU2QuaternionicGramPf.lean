import XuGap.ActualU2QuaternionicDetPositive
namespace XuGap.ActualU2QuaternionicGramPf
noncomputable section
open scoped Matrix BigOperators ComplexOrder
open ActualU2PairPfStandard ActualU2PairPfExact ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicDetPositive
open ActualU2PfaffianCongruence ActualFiniteSU2OverlapU01
variable {r:ℕ}
def pairPf (A:QMat r):ℂ := pfaffianOrdered (r*2) (Matrix.reindex finProdFinEquiv finProdFinEquiv A)
theorem pairPf_J : pairPf (Jstd r)=1 := by
  unfold pairPf Jstd
  rw [standard_pf_exact]
  simp
theorem pairPf_congr (A T:QMat r):pairPf (Tᵀ*A*T)=T.det*pairPf A := by
  unfold pairPf
  let e:PairIndex r≃Fin (r*2):=finProdFinEquiv
  change pfaffianOrdered (r*2) ((Tᵀ*A*T).submatrix e.symm e.symm)=T.det*pfaffianOrdered (r*2) (A.submatrix e.symm e.symm)
  have hh:=actual_ordered_pf_congr r (Matrix.reindex e e A) (Matrix.reindex e e T)
  rw [Matrix.det_reindex_self] at hh
  have he:(Matrix.reindex e e T)ᵀ*(Matrix.reindex e e A)*(Matrix.reindex e e T)=(Tᵀ*A*T).submatrix e.symm e.symm := by
    change (Tᵀ).submatrix e.symm e.symm*A.submatrix e.symm e.symm*T.submatrix e.symm e.symm=_
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rw [he] at hh
  exact hh
theorem quaternionic_psd_gram_pf (G:QMat r) (h:G.PosSemidef) (hq:qTransform G=G):
    pairPf (G*Jstd r)=h.sqrt.det := by
  let S:=h.sqrt
  have hS:S.PosSemidef:=h.posSemidef_sqrt
  have hSq:qTransform S=S:=qTransform_sqrt G h hq
  have hSS:S*S=G:=h.sqrt_mul_self
  have hs:S.map star=Sᵀ := by
    calc
      _ = (Sᴴ)ᵀ := rfl
      _ = _ := by rw [hS.isHermitian]
  have hrel:S*Jstd r=Jstd r*Sᵀ := by
    rw [←hs]
    exact quaternion_relation S hSq
  have he:S*Jstd r*Sᵀ=G*Jstd r := by
    rw [mul_assoc,←hrel,←mul_assoc,hSS]
  have hh:=pairPf_congr (Jstd r) Sᵀ
  rw [Matrix.transpose_transpose,he,Matrix.det_transpose,pairPf_J,mul_one] at hh
  exact hh
theorem quaternionic_gram_pf_nonnegative (G:QMat r) (h:G.PosSemidef) (hq:qTransform G=G):
    0≤pairPf (G*Jstd r) := by
  rw [quaternionic_psd_gram_pf G h hq]
  exact psd_det_nonnegative _ h.posSemidef_sqrt
theorem quaternionic_gram_pf_square (G:QMat r) (h:G.PosSemidef) (hq:qTransform G=G):
    pairPf (G*Jstd r)^2=G.det := by
  rw [quaternionic_psd_gram_pf G h hq,pow_two,←Matrix.det_mul,h.sqrt_mul_self]
theorem quaternionic_gram_pf_complete_minor (A:QMat r) (hA:qTransform A=A):
    pairPf ((Aᴴ*A)*Jstd r)=A.det := by
  have hG:(Aᴴ*A).PosSemidef:=Matrix.posSemidef_conjTranspose_mul_self A
  have hGq:qTransform (Aᴴ*A)=Aᴴ*A := by rw [qTransform_mul,qTransform_star,hA]
  have h0:=quaternionic_gram_pf_nonnegative (Aᴴ*A) hG hGq
  have h1:=quaternionic_det_nonnegative A hA
  have hs:=quaternionic_gram_pf_square (Aᴴ*A) hG hGq
  rw [Matrix.det_mul,Matrix.det_conjTranspose] at hs
  have hr:star A.det=A.det := by
    have hh:=Complex.nonneg_iff.mp h1
    apply Complex.ext <;> simp [hh.2.symm]
  rw [hr,←pow_two] at hs
  have he:=sq_eq_sq_iff_eq_or_eq_neg.mp hs
  rcases he with he|he
  · exact he
  · have hz:pairPf ((Aᴴ*A)*Jstd r)=0:=le_antisymm (he ▸ neg_nonpos.mpr h1) h0
    rw [hz] at he⊢
    exact (neg_eq_zero.mp he.symm).symm
#print axioms pairPf_J
#print axioms pairPf_congr
#print axioms quaternionic_psd_gram_pf
#print axioms quaternionic_gram_pf_nonnegative
#print axioms quaternionic_gram_pf_square
#print axioms quaternionic_gram_pf_complete_minor
end
end XuGap.ActualU2QuaternionicGramPf
