import XuGap.OriginalMarkedComplexReindex944

/-! Actual full original Gaussian indexed by physical coordinates α.
An actual roster equivalence e partitions those SAME coordinates
into retained and unused lists. Reindexing preserves the original
quadratic and volume, and selected normalized marginal is the
principal covariance compression, not a fitted independent law. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
noncomputable section
variable {α ι κ:Type} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem originalComplexSelectedMarginal944 (C:Matrix α α ℝ) (hC:C.PosDef)
    (e:(ι⊕κ)≃α) (b:ℂ) (hb:0<b.re) (x:ι→ℝ) :
    let Q:=C⁻¹
    let D:=C.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
    (∫ y:κ→ℝ,Complex.exp (-b*(originalRealQuadratic944 Q
      ((Sum.elim x y) ∘ e.symm):ℂ)/2)/originalComplexPartition944 Q b) =
      Complex.exp (-b*(originalRealQuadratic944 D⁻¹ x:ℂ)/2)/originalComplexPartition944 D⁻¹ b := by
  dsimp only
  let Q:=C⁻¹
  let Q':=Q.submatrix e e
  let C':=C.submatrix e e
  have hQ:Q.PosDef:=hC.inv
  have hQ':Q'.PosDef:=originalSelectedCovariancePD944 Q hQ e.toEmbedding
  have hQC:Q*C=1:=Matrix.nonsing_inv_mul C hC.det_pos.ne'.isUnit
  have hQ'C':Q'*C'=1:=by
    dsimp [Q',C']
    rw [submatrix_mul_equiv,hQC,submatrix_one _ e.injective]
  let A:=Q'.toBlocks₁₁
  let B:=Q'.toBlocks₁₂
  let D:=Q'.toBlocks₂₂
  have eQ:fromBlocks A B Bᴴ D=Q':=by
    have hh:=hQ'.1
    change (Q').IsHermitian at hh
    rw [←fromBlocks_toBlocks Q',isHermitian_fromBlocks_iff] at hh
    have eC:Bᴴ=Q'.toBlocks₂₁:=hh.2.1
    dsimp [A,D]
    rw [eC]
    exact fromBlocks_toBlocks Q'
  have hD:D.PosDef:=originalSelectedCovariancePD944 Q' hQ' Function.Embedding.inr
  have hB:(fromBlocks A B Bᴴ D).PosDef:=eQ.symm ▸ hQ'
  have hB':fromBlocks A B Bᴴ D*C'=1:=by rw [eQ]; exact hQ'C'
  have hm:=originalComplexMarginalNormalized944 A B D hD C' hB hB' b hb x
  rw [eQ] at hm
  change (∫ y:κ→ℝ,Complex.exp (-b*(originalRealQuadratic944 Q ((Sum.elim x y)∘e.symm):ℂ)/2)/
    originalComplexPartition944 Q b)=_
  have eqD:C'.toBlocks₁₁=C.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl):=rfl
  rw [eqD] at hm
  calc
    _ = (∫ y:κ→ℝ,Complex.exp (-b*(originalRealQuadratic944 Q' (Sum.elim x y):ℂ)/2)/originalComplexPartition944 Q' b) := by
      simp only [Q',originalQuadraticReindex944 Q e,originalPartitionReindex944 Q e b]
    _ = _ := hm

#print axioms originalComplexSelectedMarginal944
end
end XuGap
