import XuGap.OriginalMarkedJoinedSubroster944

/-! Original Lemma 11.1 used-coordinate marginal, on the same
joint selected covariance; unused coordinates are eliminated before
any connected component split. No covariance is fitted independently. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix MeasureTheory
open XuGap.Sprint19
variable {I₁ I₂ G R:Type}
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [DecidableEq G] [Fintype R]

theorem originalJoinedActualMarginal944 (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (hC:(w.cov A).PosDef) (b:ℂ) (hb:0<b.re) (x:I₁→ℝ):
    (∫ y:I₂→ℝ,originalJoinedDensity944 (w.cov A)⁻¹ b (Sum.elim x y))=
      originalJoinedDensity944 ((originalJoinedSubwindows944 w (Function.Embedding.inl)).cov A)⁻¹ b x:=by
  let C:=w.cov A
  let Q:=C⁻¹
  have hQ:Q.PosDef:=hC.inv
  have hQC:Q*C=1:=Matrix.nonsing_inv_mul C hC.det_pos.ne'.isUnit
  have hD:Q.toBlocks₂₂.PosDef:=originalSelectedCovariancePD944 Q hQ (Function.Embedding.inr)
  have hB:Q.toBlocks₁₂ᴴ=Q.toBlocks₂₁:=by
    ext i j
    change star (Q (Sum.inl j) (Sum.inr i))=Q (Sum.inr i) (Sum.inl j)
    exact congrFun (congrFun hQ.1 (Sum.inr i)) (Sum.inl j)
  have hBlocks:fromBlocks Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₁₂ᴴ Q.toBlocks₂₂=Q:=by
    rw [hB,fromBlocks_toBlocks]
  have h:=originalComplexMarginalNormalized944 Q.toBlocks₁₁ Q.toBlocks₁₂ Q.toBlocks₂₂ hD C
    (hBlocks.symm ▸ hQ) (by rwa [hBlocks]) b hb x
  rw [hBlocks] at h
  change (∫ y:I₂→ℝ,originalJoinedDensity944 Q b (Sum.elim x y))=_
  rw [originalJoinedSubCov944]
  exact h

#print axioms originalJoinedActualMarginal944
end XuGap.MagneticGrid
