import XuGap.OriginalMarkedGaussianMarginalMatrix944

/-! Original Spin Gaussian §2 selected marginal: exact complex
normalized Lebesgue Gaussian integrates unused actual coordinates
first. The shift is real, independent of complex b=β/y, and the
retained precision is the inverse of the SAME original covariance
compression. Thus no analytic-continuation or alternate density
hypothesis is needed at this finite Gaussian step. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem originalComplexMarginalUnnormalized944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (b:ℂ) (x:ι→ℝ) :
    (∫ y:κ→ℝ,Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) (Sum.elim x y):ℂ)/2)) =
      Complex.exp (-b*(originalRealQuadratic944 (originalSchur944 A B D) x:ℂ)/2) *
      originalComplexPartition944 D b := by
  simp_rw [originalSchurSquare944 A B D hD]
  let a:ℂ:=Complex.exp (-b*(originalRealQuadratic944 (originalSchur944 A B D) x:ℂ)/2)
  let f:=fun y:κ→ℝ=>Complex.exp (-b*(originalRealQuadratic944 D y:ℂ)/2)
  have eq (y:κ→ℝ):
      Complex.exp (-b*((originalRealQuadratic944 (originalSchur944 A B D) x+
        originalRealQuadratic944 D ((D⁻¹*Bᴴ)*ᵥx+y)):ℂ)/2)=
      a*f ((D⁻¹*Bᴴ)*ᵥx+y) := by
    dsimp [a,f]
    rw [←Complex.exp_add]
    congr 1;ring
  push_cast
  simp_rw [eq]
  rw [integral_const_mul]
  change a*(∫ y,f ((D⁻¹*Bᴴ)*ᵥx+y))=a*(∫ y,f y)
  rw [integral_add_left_eq_self]

theorem originalComplexBlockIntegrable944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hQ:(fromBlocks A B Bᴴ D).PosDef) (b:ℂ) (hb:0<b.re) :
    Integrable (fun z:ι⊕κ→ℝ=>Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) z:ℂ)/2)) := by
  by_contra h
  have h0:=integral_undef h
  have hp:0<‖originalComplexPartition944 (fromBlocks A B Bᴴ D) b‖:=(originalComplexPartitionCompare944 _ hQ b hb).1
  unfold originalComplexPartition944 at hp
  rw [h0,norm_zero] at hp
  exact (lt_irrefl _ hp)

theorem originalComplexPartitionFactor944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef)
    (hQ:(fromBlocks A B Bᴴ D).PosDef) (b:ℂ) (hb:0<b.re) :
    originalComplexPartition944 (fromBlocks A B Bᴴ D) b=
      originalComplexPartition944 (originalSchur944 A B D) b*originalComplexPartition944 D b := by
  let f:=fun z:ι⊕κ→ℝ=>Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) z:ℂ)/2)
  let E:((ι⊕κ)→ℝ) ≃ᵐ ((ι→ℝ)×(κ→ℝ)):=MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)
  have hp:=volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι⊕κ=>ℝ)
  have hf:Integrable f:=originalComplexBlockIntegrable944 A B D hQ b hb
  have hprod:Integrable (fun z:(ι→ℝ)×(κ→ℝ)=>f (Sum.elim z.1 z.2)) (volume.prod volume):=by
    rw [←Measure.volume_eq_prod]
    exact (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding E.symm)).2 hf
  have hchange:(∫ z,f z)=(∫ z:(ι→ℝ)×(κ→ℝ),f (Sum.elim z.1 z.2) ∂volume.prod volume):=by
    rw [←Measure.volume_eq_prod]
    exact (hp.integral_comp' f).symm
  change (∫ z,f z)=_
  rw [hchange,integral_prod _ hprod]
  simp only [f]
  simp_rw [originalComplexMarginalUnnormalized944 A B D hD b]
  rw [integral_mul_const]
  rfl

/-- Original retained principal covariance determines the exact
normalized marginal, all complementary coordinates integrated
against the SAME original complex density. -/
theorem originalComplexMarginalNormalized944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef)
    (C:Matrix (ι⊕κ) (ι⊕κ) ℝ)
    (hQ:(fromBlocks A B Bᴴ D).PosDef)
    (hC:fromBlocks A B Bᴴ D*C=1) (b:ℂ) (hb:0<b.re) (x:ι→ℝ) :
    (∫ y:κ→ℝ,Complex.exp (-b*(originalRealQuadratic944 (fromBlocks A B Bᴴ D) (Sum.elim x y):ℂ)/2)/
        originalComplexPartition944 (fromBlocks A B Bᴴ D) b) =
      Complex.exp (-b*(originalRealQuadratic944 (C.toBlocks₁₁)⁻¹ x:ℂ)/2)/
        originalComplexPartition944 (C.toBlocks₁₁)⁻¹ b := by
  rw [integral_div,originalComplexMarginalUnnormalized944 A B D hD b,
    originalComplexPartitionFactor944 A B D hD hQ b hb]
  have hd:originalComplexPartition944 D b≠0:=norm_pos_iff.mp (originalComplexPartitionCompare944 D hD b hb).1
  have hs:originalComplexPartition944 (originalSchur944 A B D) b≠0:=
    norm_pos_iff.mp (originalComplexPartitionCompare944 _ (originalSchurPositive944 A B D hD C hQ hC) b hb).1
  have eq:=originalSchurInverse944 A B D hD C hC
  rw [←eq]
  field_simp [hd,hs]
  ring

#print axioms originalComplexMarginalUnnormalized944
#print axioms originalComplexBlockIntegrable944
#print axioms originalComplexPartitionFactor944
#print axioms originalComplexMarginalNormalized944
end
end XuGap
