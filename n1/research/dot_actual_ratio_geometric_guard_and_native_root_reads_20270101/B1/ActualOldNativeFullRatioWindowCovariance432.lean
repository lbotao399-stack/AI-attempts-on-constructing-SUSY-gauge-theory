import ActualOldNativeFullWindowPadInverse432
import OriginalActualSelectedWindowMean851

/-! Exact FULL original NativeWindowRoster covariance,
not just selected active submatrix. The actual padded
own-window inverse at each full physical center (including
inactive identity-completed center) gives Rtilde' P=P Rtilde
when the original full Gram and simultaneous physical
same-color-block window map are transported. This yields
the true Csym, E=A Csym−I and original mean/residual maps.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open scoped Matrix BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
variable (A A':Matrix G G ℝ)(O O':NativeWindowRoster G)(P:Matrix G G ℝ)
variable (hA:A.PosDef)(hA':A'.PosDef)
variable (hP:P.transpose*P=1)(hP':P*P.transpose=1)
variable (hGram:A'=P*A*P.transpose)

theorem actualOldNativeFullWindowPadMove432(i j:G)
    (hPatch:actualOldNativeFullWindowDiag432 O' i*P=
      P*actualOldNativeFullWindowDiag432 O j):
    actualOldNativeFullWindowPad432 A' O' i=
      P*actualOldNativeFullWindowPad432 A O j*P.transpose:=by
  have hd:actualOldNativeFullWindowDiag432 O' i=
      P*actualOldNativeFullWindowDiag432 O j*P.transpose:=by
    rw [←hPatch,Matrix.mul_assoc,hP',Matrix.mul_one]
  rw [actualOldNativeFullWindowPadDiagEq432,actualOldNativeFullWindowPadDiagEq432,hGram,hd]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
  rw [←hP']
  congr 2
  simp [Matrix.mul_assoc,←Matrix.mul_assoc P.transpose P,hP]

theorem actualOldNativeFullWindowPadInvMove432(i j:G)
    (hPatch:actualOldNativeFullWindowDiag432 O' i*P=
      P*actualOldNativeFullWindowDiag432 O j):
    (actualOldNativeFullWindowPad432 A' O' i)⁻¹=
      P*(actualOldNativeFullWindowPad432 A O j)⁻¹*P.transpose:=by
  apply Matrix.inv_eq_right_inv
  rw [actualOldNativeFullWindowPadMove432 A A' O O' P hP hP' hGram i j hPatch]
  calc
    _=P*actualOldNativeFullWindowPad432 A O j*(P.transpose*P)*
      (actualOldNativeFullWindowPad432 A O j)⁻¹*P.transpose:=by noncomm_ring
    _=1:=by
      rw [hP,Matrix.mul_one,actualOldNativeFullWindowPadInverseEq432 A O hA j,
        ←Matrix.mul_assoc P,actualOldNativeFullWindowPadInverseRight432 A O hA j,
        Matrix.mul_one,hP']

/-- When P_{ij} can mix the actual physical color block
at its signed-stored link, the two centers must have the
same mapped whole own-window. This is the full-column
same-link receipt for ALL centers, not only active. -/
variable (hPatch:∀i j,P i j≠0→actualOldNativeFullWindowDiag432 O' i*P=
  P*actualOldNativeFullWindowDiag432 O j)

theorem actualOldNativeFullRtildeMove432:
    actualRtilde A' O' 0*P=P*actualRtilde A O 0:=by
  classical
  ext x j
  let Z:=P*(actualOldNativeFullWindowPad432 A O j)⁻¹*P.transpose
  have he:∀i,actualRtilde A' O' 0 x i*P i j=Z x i*P i j:=by
    intro i
    by_cases hz:P i j=0
    · simp [hz]
    rw [actualOldNativeFullWindowPadColumn432 A' O' hA' i x,
      actualOldNativeFullWindowPadInvMove432 A A' O O' P hA hP hP' hGram i j (hPatch i j hz)]
  simp only [Matrix.mul_apply]
  simp_rw [he]
  have hZ:Z*P=P*(actualOldNativeFullWindowPad432 A O j)⁻¹:=by
    unfold Z
    simp [Matrix.mul_assoc,hP]
  have h:=congrArg (fun B:Matrix G G ℝ=>B x j) hZ
  simp only [Matrix.mul_apply] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [actualOldNativeFullWindowPadColumn432 A O hA j i]

theorem actualOldNativeFullRtildeCongr432:
    actualRtilde A' O' 0=P*actualRtilde A O 0*P.transpose:=by
  rw [←actualOldNativeFullRtildeMove432 A A' O O' P hA hA' hP hP' hGram hPatch,
    Matrix.mul_assoc,hP',Matrix.mul_one]

theorem actualOldNativeFullSymCovarianceMove432:
    actualSymCovariance A' O'=P*actualSymCovariance A O*P.transpose:=by
  unfold actualSymCovariance
  rw [actualOldNativeFullRtildeCongr432 A A' O O' P hA hA' hP hP' hGram hPatch]
  simp [Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem actualOldNativeFullRatioDefectMove432:
    A'*actualSymCovariance A' O'-1=
      P*(A*actualSymCovariance A O-1)*P.transpose:=by
  rw [actualOldNativeFullSymCovarianceMove432 A A' O O' P hA hA' hP hP' hGram hPatch,
    hGram,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hP']
  simp [Matrix.mul_assoc,←Matrix.mul_assoc P.transpose P,hP]

theorem actualOldNativeFullMeanMove432(j:G→ℝ):
    actualFullMean A' O' (P*ᵥj)=P*ᵥactualFullMean A O j:=by
  unfold actualFullMean
  rw [actualOldNativeFullRtildeCongr432 A A' O O' P hA hA' hP hP' hGram hPatch]
  simp [Matrix.transpose_mul,Matrix.neg_mulVec,Matrix.mulVec_neg,←Matrix.mulVec_mulVec,
    Matrix.mul_assoc,←Matrix.mul_assoc P.transpose P,hP]

theorem actualOldNativeFullLinearRatioResidualMove432(j:G→ℝ):
    A'*ᵥactualFullMean A' O' (P*ᵥj)+P*ᵥj=
      P*ᵥ(A*ᵥactualFullMean A O j+j):=by
  rw [actualOldNativeFullMeanMove432 A A' O O' P hA hA' hP hP' hGram hPatch,hGram]
  simp [Matrix.mulVec_add,←Matrix.mulVec_mulVec,Matrix.mul_assoc,←Matrix.mul_assoc P.transpose P,hP]

end
end Step17Source.Occupied.Marked
