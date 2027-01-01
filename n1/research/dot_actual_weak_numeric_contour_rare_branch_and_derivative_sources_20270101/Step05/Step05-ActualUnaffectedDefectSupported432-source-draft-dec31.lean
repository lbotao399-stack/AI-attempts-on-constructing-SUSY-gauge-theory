import OriginalActualUnaffectedDefect851

/-! Gram comparison between actual retained and flat retained rows.
Only the literal nonzero FLAT RETAINED column support needs a local
row-difference cap. The full flat/truncated tail is a separate global
numerical estimate; no exterior raw-field weak hypothesis. -/
namespace XuGap.ActualUnaffectedDefect851
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {I J:Type}[Fintype I][Fintype J]
theorem gramDifferenceRowSupported432 (P P0:Matrix I J ℝ)(q:J)(Bc Br Bc0 BrDiff:ℝ)
    (hBr:0≤Br)(hBrDiff:0≤BrDiff)
    (hCol:∑ i:I,|P i q-P0 i q|≤Bc)
    (hOldCol:∑ i:I,|P0 i q|≤Bc0)
    (hRow:∀ i:I,∑ j:J,|P i j|≤Br)
    (hRowDiff:∀ i:I,P0 i q≠0→∑ j:J,|P i j-P0 i j|≤BrDiff):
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
      apply Finset.sum_le_sum
      intro i _
      refine add_le_add (mul_le_mul_of_nonneg_left (hRow i) (abs_nonneg _)) ?_
      by_cases hz:P0 i q=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hRowDiff i hz) (abs_nonneg _)
    _≤_:=by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hCol hBr) (mul_le_mul_of_nonneg_right hOldCol hBrDiff)


end
end XuGap.ActualUnaffectedDefect851
#print axioms XuGap.ActualUnaffectedDefect851.gramDifferenceRowSupported432
