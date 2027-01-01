import ActualOldNativeRatioOccurrenceCore432
import ActualOldNativeRatioResidualCap432
/-! Original linear nonconstant ratio coefficient uses the true
window-column mean -Rtilde^T j, NOT -Rtilde j. Its residual is
-A D^T A^-1 j with the same actual exterior defect D. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualRowColQuadratic851 XuGap.ActualSelectedCovarianceDerived851
 XuGap.ActualPrincipalPathPower851
open scoped Matrix BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeRatioLinearResidualIdentity432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(j:G→ℝ):
    A*ᵥactualFullMean A O j+j=
      -((A*(actualDefect A O 0)ᵀ*A⁻¹)*ᵥj):=by
  let D:=actualDefect A O 0
  let R:=actualRtilde A O 0
  have hInv:A⁻¹*A=1:=Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hInv':A*A⁻¹=1:=Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hE:A*R-1=D:=by simp [D,R,actualDefect]
  have hRt:R= A⁻¹ + A⁻¹*D:=by
    rw [←hE,Matrix.mul_sub,←Matrix.mul_assoc,hInv,one_mul,Matrix.mul_one]
    abel
  have hSym:Aᵀ=A:=by
    have hh:Aᴴ=A:=hA.1
    ext i j
    simpa [Matrix.conjTranspose] using congrArg (fun X:Matrix G G ℝ=>X i j) hh
  have hSymI:(A⁻¹)ᵀ=A⁻¹:=by rw [Matrix.transpose_nonsing_inv,hSym]
  have ht:Rᵀ=A⁻¹+Dᵀ*A⁻¹:=by rw [hRt,Matrix.transpose_add,Matrix.transpose_mul,hSymI]
  rw [actualFullMean,Matrix.neg_mulVec]
  change A*ᵥ (-(Rᵀ*ᵥj))+j=_
  rw [ht,Matrix.add_mulVec,Matrix.mulVec_neg,Matrix.mulVec_add,
    Matrix.mulVec_mulVec,hInv',Matrix.one_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  abel
theorem actualOldNativeRatioLinearResidualBound432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(j:G→ℝ)
    (B K ε J:ℝ)(hB:0≤B)(hK:0≤K)(hε:0≤ε)(hJ:0≤J)
    (hArow:rowCap A B)(hIrow:rowCap A⁻¹ K)(hDcol:colCap (actualDefect A O 0) ε)
    (hJcap:∀i,|j i|≤J)(i:G):
    |(A*ᵥactualFullMean A O j+j) i|≤B*(ε*K)*J:=by
  have hDrow:rowCap (actualDefect A O 0)ᵀ ε:=by
    intro i
    simpa using hDcol i
  have hDI:=actualAbsRowMul (actualDefect A O 0)ᵀ A⁻¹ ε K hε hK hDrow hIrow
  have hADI:=actualAbsRowMul A ((actualDefect A O 0)ᵀ*A⁻¹) B (ε*K) hB (mul_nonneg hε hK) hArow hDI
  rw [actualOldNativeRatioLinearResidualIdentity432 A hA O j,Pi.neg_apply,abs_neg,Matrix.mul_assoc]
  change |∑x:G, (A*((actualDefect A O 0)ᵀ*A⁻¹)) i x*j x|≤_
  calc
    _≤∑x:G,|(A*((actualDefect A O 0)ᵀ*A⁻¹)) i x*j x|:=Finset.abs_sum_le_sum_abs ..
    _≤∑x:G,|(A*((actualDefect A O 0)ᵀ*A⁻¹)) i x| * J:=by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hJcap x) (abs_nonneg _)
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hADI i) hJ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearResidualIdentity432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioLinearResidualBound432
