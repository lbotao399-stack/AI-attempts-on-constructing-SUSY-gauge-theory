import OriginalActualOwnerMismatchDefectPrice851

/-! Actual full flat Gram identity is used before subtracting
transported/truncated M,N. A weak numerical row difference on the
true localized chart and absolute row/column prices control the
original defect in (10.13–14), with no assumed truncated isometry. -/
namespace XuGap.ActualUnaffectedDefect851
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {I J:Type}[Fintype I][Fintype J]

theorem gramDifferenceRow (P P0:Matrix I J ℝ)(q:J)(Bc Br Bc0 BrDiff:ℝ)
    (hBr:0≤Br)(hBrDiff:0≤BrDiff)
    (hCol:∑ i:I,|P i q-P0 i q|≤Bc)
    (hOldCol:∑ i:I,|P0 i q|≤Bc0)
    (hRow:∀ i:I,∑ j:J,|P i j|≤Br)
    (hRowDiff:∀ i:I,∑ j:J,|P i j-P0 i j|≤BrDiff):
    (∑ j:J,|(Pᵀ*P-P0ᵀ*P0) q j|)≤Bc*Br+Bc0*BrDiff:=by
  have hex(j:J):(Pᵀ*P-P0ᵀ*P0) q j=
      ∑ i:I,((P i q-P0 i q)*P i j+P0 i q*(P i j-P0 i j)):=by
    simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_add_distrib,sub_mul,mul_sub,Finset.sum_sub_distrib]
    ring
  have hpoint(j:J):|(Pᵀ*P-P0ᵀ*P0) q j|≤
      ∑ i:I,(|P i q-P0 i q| * |P i j|+|P0 i q| * |P i j-P0 i j|):=by
    rw [hex]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul])
  calc
    _≤∑ j:J,∑ i:I,(|P i q-P0 i q| * |P i j|+|P0 i q| * |P i j-P0 i j|):=Finset.sum_le_sum (fun j _=>hpoint j)
    _=∑ i:I,(|P i q-P0 i q| *(∑ j:J,|P i j|)+|P0 i q| *(∑ j:J,|P i j-P0 i j|)):=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _≤∑ i:I,(|P i q-P0 i q| *Br+|P0 i q| *BrDiff):=by
      exact Finset.sum_le_sum (fun i _=>add_le_add (mul_le_mul_of_nonneg_left (hRow i) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hRowDiff i) (abs_nonneg _)))
    _≤_:=by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hCol hBr) (mul_le_mul_of_nonneg_right hOldCol hBrDiff)

variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
open ActualSixPhysicalRows851 ActualOwnerMismatchDefectPrice851

theorem actualDefectFromFlat (D:Rows F B C K)
    (M0:Matrix (InputRow F B) (CC C) ℝ)(N0:Matrix K (CC C) ℝ)
    (hFlat:M0ᵀ*M0+N0ᵀ*N0=1)(q:CC C)(EM EN:ℝ)
    (hM:∑ p:CC C,|(D.Mᵀ*D.M-M0ᵀ*M0) q p|≤EM)
    (hN:∑ p:CC C,|(D.Nᵀ*D.N-N0ᵀ*N0) q p|≤EN):
    ∑ p:CC C,|defectMatrix D q p|≤EM+EN:=by
  have hEq: defectMatrix D= -(D.Mᵀ*D.M-M0ᵀ*M0)-(D.Nᵀ*D.N-N0ᵀ*N0):=by
    unfold defectMatrix
    rw [←hFlat]
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply]
    ring
  rw [hEq]
  calc
    _≤∑ p:CC C,(|(D.Mᵀ*D.M-M0ᵀ*M0) q p|+|(D.Nᵀ*D.N-N0ᵀ*N0) q p|):=by
      apply Finset.sum_le_sum
      intro p _
      let a:ℝ:=(D.Mᵀ*D.M-M0ᵀ*M0) q p
      let b:ℝ:=(D.Nᵀ*D.N-N0ᵀ*N0) q p
      change |-a-b|≤|a|+|b|
      rw [show -a-b=-(a+b) by ring,abs_neg]
      exact abs_add_le a b
    _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add hM hN

end
end XuGap.ActualUnaffectedDefect851
#print axioms XuGap.ActualUnaffectedDefect851.gramDifferenceRow
#print axioms XuGap.ActualUnaffectedDefect851.actualDefectFromFlat
