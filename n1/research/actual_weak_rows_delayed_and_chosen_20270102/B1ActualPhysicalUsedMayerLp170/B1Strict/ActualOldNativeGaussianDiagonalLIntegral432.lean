import ActualOldNativeGaussianDiagonalHalfReserve432
/-! Exact positive lintegral diagonal endpoint bound, finite by the
original same Gaussian theorem, avoids totalized integral shortcut. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianDiagonalLIntegral432(C:Matrix I I ℝ)(hC:C.PosDef)(B:ℝ)(hB:0<B)
    (hR:∀i:I,∑j:I,|C i j|≤B)(hCol:∀j:I,∑i:I,|C i j|≤B)
    (d:I→ℝ)(p:ℝ)(hp:0≤p)(hd:∀i,0≤d i)(hHit:∀i,4*p*d i*B≤1):
    (∫⁻z,ENNReal.ofReal (Real.exp (p*(∑i:I,d i*(z i)^2))) ∂originalGaussianMeasure944 C⁻¹)≤
      ENNReal.ofReal (Real.exp (2*p*B*(∑i:I,d i))):=by
  let Q:=C⁻¹
  let T:Matrix I I ℝ:=(2*p)•Matrix.diagonal d
  have hUpper:=actualOldNativeGaussianRowColUpper432 C B hC.isHermitian hR hCol
  obtain ⟨hT,hHalf⟩:=actualOldNativeGaussianDiagonalHalfReserve432 C hC B hB hUpper d p hp hd hHit
  have hQC:Q*C=1:=Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit
  have hM:=originalGaussianMomentBound944 C Q T hC.inv hQC hT hHalf
  have hq(z:I→ℝ):originalRealQuadratic944 T z/2=p*(∑i:I,d i*(z i)^2):=by
    have he:=originalRealQuadraticDiagonal944 d z
    unfold T
    simp only [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
    change 2*p*originalRealQuadratic944 (Matrix.diagonal d) z/2=_
    rw [he]
    ring
  have htrace:Matrix.trace (C*T)≤2*p*B*(∑i:I,d i):=by
    unfold T
    rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    have hD(i:I):C i i≤B:=(le_abs_self _).trans ((Finset.single_le_sum (f:=fun j:I=>|C i j|)
      (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans (hR i))
    calc
      _≤2*p*(∑i:I,d i*B):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold Matrix.trace
        apply Finset.sum_le_sum
        intro i _
        change (C*Matrix.diagonal d) i i≤d i*B
        rw [Matrix.mul_diagonal]
        exact mul_le_mul_of_nonneg_right (hD i) (hd i) |>.trans_eq (mul_comm _ _)
      _=_:=by rw [←Finset.sum_mul];ring
  simp_rw [hq] at hM
  exact hM.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr htrace))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianDiagonalLIntegral432
