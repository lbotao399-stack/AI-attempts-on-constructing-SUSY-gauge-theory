import OriginalActualFullIncidentNativeCombined432

/-! Actual full original Gaussian indexed by physical coordinates α.
An actual roster equivalence e partitions those SAME coordinates
into retained and unused lists. Reindexing preserves the original
quadratic and volume, and selected normalized marginal is the
principal covariance compression, not a fitted independent law. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
set_option maxHeartbeats 500000
noncomputable section
variable {α ι κ:Type} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq α] in
theorem originalQuadraticReindex944 {η:Type} [Fintype η] [DecidableEq η]
    (A:Matrix α α ℝ) (e:η≃α) (x:η→ℝ) :
    originalRealQuadratic944 (A.submatrix e e) x =
      originalRealQuadratic944 A (x∘e.symm) := by
  unfold originalRealQuadratic944
  rw [submatrix_mulVec_equiv]
  simp only [dotProduct,Pi.star_apply,Function.comp_apply,star_trivial]
  simpa only [e.symm_apply_apply] using e.sum_comp (fun j=>x (e.symm j)*(A*ᵥ(x∘e.symm)) j)

omit [DecidableEq α] in
theorem originalPartitionReindex944 {η:Type} [Fintype η] [DecidableEq η]
    (A:Matrix α α ℝ) (e:η≃α) (b:ℂ) :
    originalComplexPartition944 (A.submatrix e e) b=originalComplexPartition944 A b := by
  unfold originalComplexPartition944
  simp_rw [originalQuadraticReindex944 A e]
  have P:=volume_measurePreserving_piCongrLeft (fun _ : α=>ℝ) e
  have h:=P.integral_comp' (fun z:α→ℝ=>Complex.exp (-b*(originalRealQuadratic944 A z:ℂ)/2))
  have hE (z:η→ℝ) : (Equiv.piCongrLeft (fun _ : α=>ℝ) e) z=z∘e.symm := by
    funext j
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp [Function.comp_def]
  simpa only [MeasurableEquiv.coe_piCongrLeft,Function.comp_def,hE] using h


#print axioms originalQuadraticReindex944
#print axioms originalPartitionReindex944
end
end XuGap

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
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeOriginalJoinedDensityUsed432
    (C:Matrix I I ℝ)(hC:C.PosDef)(S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)(z:S→ℝ):
    let e:({i:I // i∈S}⊕{i:I // i∉S})≃I:=Equiv.sumCompl (fun i:I=>i∈S)
    let D:=C.submatrix (fun i:S=>i.val) (fun i:S=>i.val)
    (∫u:{i:I // i∉S}→ℝ,MagneticGrid.originalJoinedDensity944 (y⁻¹•C⁻¹) β ((Sum.elim z u)∘e.symm))=
      MagneticGrid.originalJoinedDensity944 (y⁻¹•D⁻¹) β z:=by
  intro e D
  have hD:D.PosDef:=hC.submatrix Subtype.val_injective
  have hc:(y•C).PosDef:=hC.smul hy
  have eqC:(y•C)⁻¹=y⁻¹•C⁻¹:=by
    exact Matrix.inv_smul' C (Units.mk0 y hy.ne') hC.det_pos.ne'.isUnit
  have eqD:(y•D)⁻¹=y⁻¹•D⁻¹:=by
    exact Matrix.inv_smul' D (Units.mk0 y hy.ne') hD.det_pos.ne'.isUnit
  have h:=originalComplexSelectedMarginal944 (y•C) hc e β hβ z
  have he:(y•C).submatrix (e∘Sum.inl) (e∘Sum.inl)=y•D:=rfl
  dsimp only at h
  rw [eqC,he,eqD] at h
  exact h
end
end XuGap
#print axioms XuGap.actualOldNativeOriginalJoinedDensityUsed432
