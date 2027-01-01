import ActualLemma11UsedMarginalExtraction432

/-! Exact original normalized Schur Gaussian marginal on an
arbitrary genuine positive precision Q and its true covariance.
For ratio positive tilt Q is the actual shifted precision
ONLY for moment estimates. Same actual finite coordinate
permutation and original partition formula. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

theorem actualOldRatioPositiveGaussianPrincipalMarginal432
    (Cov:Matrix I I ℝ)(hCov:Cov.PosDef)(U:Finset I)(x:↥U→ℝ):
    (∫y:{i:I//i∉U}→ℝ,
      actualComplexDensity Cov⁻¹ 1 (Sum.elim x y∘(actualUsedUnusedEquiv U).symm))=
      actualComplexDensity ((Cov.submatrix (fun i:↥U=>i.val) (fun i:↥U=>i.val))⁻¹) 1 x:=by
  classical
  let e:=actualUsedUnusedEquiv U
  let C:=Cov.submatrix e e
  let Q:=Cov⁻¹ |>.submatrix e e
  have hQ:Q.PosDef:=originalSelectedCovariancePD944 Cov⁻¹ hCov.inv e.toEmbedding
  have hmul:Q*C=1:=by
    dsimp [Q,C]
    rw [Matrix.submatrix_mul_equiv,Matrix.nonsing_inv_mul _ hCov.det_pos.ne'.isUnit]
    exact Matrix.submatrix_one_equiv e
  have hU:C.toBlocks₁₁=Cov.submatrix (fun i:↥U=>i.val) (fun i:↥U=>i.val):=rfl
  have hD:Q.toBlocks₂₂.PosDef:=originalSelectedCovariancePD944 Q hQ Function.Embedding.inr
  have hh:Qᴴ=Q:=hQ.isHermitian
  have h21:Q.toBlocks₂₁=Q.toBlocks₁₂ᴴ:=by
    ext i j
    have he:=congrFun (congrFun hh (.inr i)) (.inl j)
    exact he.symm
  have hB:Q=fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂:=by
    rw [←h21,fromBlocks_toBlocks]
  have hm:=originalComplexMarginalNormalized944 Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₂
    hD C (hB ▸ hQ) (hB ▸ hmul) 1 (by norm_num) x
  simp_rw [actualComplexDensityReindex Cov⁻¹ hCov.inv e 1 (by norm_num)]
  change (∫y,actualComplexDensity Q 1 (Sum.elim x y))=_
  rw [actualComplexDensity,hB,hm,hU]
  rfl

end
end Step17Source.Occupied.Marked
