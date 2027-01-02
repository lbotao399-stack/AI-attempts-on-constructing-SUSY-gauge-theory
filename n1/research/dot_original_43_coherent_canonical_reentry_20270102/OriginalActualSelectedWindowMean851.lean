import ActualOldNativeSelectedCovarianceUnified432
import Mathlib.Tactic

/-! Original mean is -Rtilde^T j on the SAME full selected Gram.
Actual selected mean is its inherited coordinate restriction and its
affine residual is produced by the exact same window defect. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix XuGap.Sprint19 ActualSelectedGramWindowBinding851
 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]

def actualFullMean (A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ):G→ℝ:=
  -(actualRtilde A O 0)ᵀ *ᵥ j

theorem actualMeanResidualIdentity (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(j:G→ℝ):
    A *ᵥ actualFullMean A O j+j = -((A*(actualDefect A O 0)ᵀ*A⁻¹) *ᵥ j):=by
  have hSym:(A⁻¹)ᵀ=A⁻¹:=by
    have h:=hA.inv.1
    ext i k
    have hh:=congrArg (fun X:Matrix G G ℝ=>X i k) h
    simpa [Matrix.conjTranspose_apply] using hh
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hE:=congrArg Matrix.transpose (actualWindowErrorIdentity A hA O)
  rw [Matrix.transpose_mul,Matrix.transpose_sub,hSym] at hE
  have hMat:A*(actualDefect A O 0)ᵀ*A⁻¹=A*(actualRtilde A O 0)ᵀ-1:=by
    rw [Matrix.mul_assoc,hE,Matrix.mul_sub,hInv]
  unfold actualFullMean
  rw [hMat,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,Matrix.mulVec_neg,Matrix.mulVec_mulVec]
  abel

theorem actualOriginalSelectedMean (w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀ i:I,O.patch (w.loc i)=w.patch i)(i:I):
    w.mean A i=actualFullMean (fullSelectedGram w A) O (fullSelectedSource w A) (w.loc i):=by
  classical
  unfold Windows.mean actualFullMean
  rw [Matrix.neg_mulVec]
  simp only [Pi.neg_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct]
  have he:(∑ x:G,(actualRtilde (fullSelectedGram w A) O 0)ᵀ (w.loc i) x*fullSelectedSource w A x)=
      ∑ x∈w.patch i,w.entry A i x*fullSelectedSource w A x:=by
    simp only [Matrix.transpose_apply]
    simp_rw [←actualSelectedRtildeEntry w A O hO i]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx=>by simp [Windows.entry,hx])).symm
  rw [he]
  calc
    _ = ∑ x:w.patch i,w.entry A i x * fullSelectedSource w A x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [←actualSourceRestriction w A i x]
      simp [Windows.entry,x.property]
    _ = _ := (Finset.sum_subtype (p := fun x:G=>x∈w.patch i) (w.patch i) (fun _=>Iff.rfl)
        (fun x=>w.entry A i x * fullSelectedSource w A x)).symm

omit [DecidableEq G] in
theorem actualRowVectorBound (A:Matrix G G ℝ)(j:G→ℝ)(K B:ℝ)(hB:0≤B)
    (hA:rowCap A K)(hj:∀ x,|j x|≤B)(x:G):
    |(A *ᵥ j) x|≤K*B:=by
  rw [Matrix.mulVec,dotProduct]
  calc
    _≤∑ y:G,|A x y*j y|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ y:G,|A x y| * B:=by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hj y) (abs_nonneg _)
    _=(∑ y:G,|A x y|)*B:=by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (hA x) hB

theorem actualOriginalMeanResidualBound (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)
    (j:G→ℝ)(BA K ε B:ℝ)(hBA:0≤BA)(hK:0≤K)(hε:0≤ε)(hB:0≤B)
    (hArow:rowCap A BA)(hIrow:rowCap A⁻¹ K)
    (hEcol:colCap (actualDefect A O 0) ε)(hj:∀ x,|j x|≤B)(x:G):
    |(A *ᵥ actualFullMean A O j+j) x|≤BA*ε*K*B:=by
  have hErow:rowCap (actualDefect A O 0)ᵀ ε:=hEcol
  have hAE:=actualAbsRowMul A (actualDefect A O 0)ᵀ BA ε hBA hε hArow hErow
  have hF:=actualAbsRowMul (A*(actualDefect A O 0)ᵀ) A⁻¹ (BA*ε) K
    (mul_nonneg hBA hε) hK hAE hIrow
  rw [actualMeanResidualIdentity A hA O j,Pi.neg_apply,abs_neg]
  exact actualRowVectorBound _ j (BA*ε*K) B hB hF hj x

end
end XuGap.ActualSelectedWindowMean851
#print axioms XuGap.ActualSelectedWindowMean851.actualMeanResidualIdentity
#print axioms XuGap.ActualSelectedWindowMean851.actualOriginalSelectedMean
#print axioms XuGap.ActualSelectedWindowMean851.actualRowVectorBound
#print axioms XuGap.ActualSelectedWindowMean851.actualOriginalMeanResidualBound
