import ActualOldNativeJoinedDensityUsedNormSlice432
namespace XuGap
open Matrix MeasureTheory
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeJoinedDensityUsedIntegral432
    (C:Matrix I I ℝ)(hC:C.PosDef)(S:Finset I)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (F:(S→ℝ)→ℂ)(hm:Measurable F)
    (hUsed:Integrable (fun z=>MagneticGrid.originalJoinedDensity944
      (y⁻¹•(C.submatrix (fun i:S=>i.val) (fun i:S=>i.val))⁻¹) β z*F z)):
    let Q:=y⁻¹•C⁻¹
    let P:=y⁻¹•(C.submatrix (fun i:S=>i.val) (fun i:S=>i.val))⁻¹
    Integrable (fun z:I→ℝ=>MagneticGrid.originalJoinedDensity944 Q β z*F (fun i:S=>z i.val)) ∧
    (∫z:I→ℝ,MagneticGrid.originalJoinedDensity944 Q β z*F (fun i:S=>z i.val))=
      ∫z:S→ℝ,MagneticGrid.originalJoinedDensity944 P β z*F z:=by
  classical
  intro Q P
  let U:Type:={i:I // i∉S}
  let e:(S⊕U)≃I:=Equiv.sumCompl (fun i:I=>i∈S)
  let E1:((S→ℝ)×(U→ℝ))≃ᵐ((S⊕U)→ℝ):=(MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)).symm
  let E2:((S⊕U)→ℝ)≃ᵐ(I→ℝ):=MeasurableEquiv.piCongrLeft (fun _ :I=>ℝ) e
  let E:=E1.trans E2
  have hp1:MeasurePreserving E1 (volume.prod volume) volume:=by
    rw [←Measure.volume_eq_prod]
    exact volume_measurePreserving_sumPiEquivProdPi_symm (fun _ :S⊕U=>ℝ)
  have hp2:MeasurePreserving E2 volume volume:=volume_measurePreserving_piCongrLeft (fun _ :I=>ℝ) e
  have hp:MeasurePreserving E (volume.prod volume) volume:=hp2.comp hp1
  have hE (z:(S→ℝ)×(U→ℝ)):E z=(Sum.elim z.1 z.2)∘e.symm:=by
    change (Equiv.piCongrLeft (fun _ :I=>ℝ) e) (Sum.elim z.1 z.2)=_
    funext j
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp
  have hKeep (z:(S→ℝ)×(U→ℝ)):(fun i:S=>E z i.val)=z.1:=by
    rw [hE]
    funext i
    have he:e.symm i.val=Sum.inl i:=e.symm_apply_apply (.inl i)
    simp [he]
  let d:=MagneticGrid.originalJoinedDensity944 Q β
  let p:=MagneticGrid.originalJoinedDensity944 P β
  let f:=fun z:I→ℝ=>d z*F (fun i:S=>z i.val)
  let g:=fun z:(S→ℝ)×(U→ℝ)=>d (E z)*F z.1
  have hmD:Measurable d:=actualOldNativeJoinedDensityMeas432 Q β
  have hQ:Q.PosDef:=hC.inv.smul (inv_pos.2 hy)
  have h0:Integrable (fun z:(S→ℝ)×(U→ℝ)=>d (E z)) (volume.prod volume):=
    (hp.integrable_comp_emb E.measurableEmbedding).2 (actualOldNativeJoinedDensityIntegrable432 Q hQ β hβ)
  have hmG:Measurable g:=(hmD.comp E.measurable).mul (hm.comp measurable_fst)
  let c:ℝ:=(‖β‖/β.re)^((Fintype.card I:ℝ)/2)/(‖β‖/β.re)^((Fintype.card S:ℝ)/2)
  have hNorm (z:S→ℝ):(∫u:U→ℝ,‖g (z,u)‖)=c*‖p z*F z‖:=by
    simp only [g,norm_mul,hE]
    rw [integral_mul_const,actualOldNativeJoinedDensityUsedNormSlice432 C hC S y hy β hβ z]
    change (c*‖p z‖)*‖F z‖=c*(‖p z‖*‖F z‖)
    ring
  have hG:Integrable g (volume.prod volume):=by
    apply (integrable_prod_iff hmG.aestronglyMeasurable).2
    refine ⟨?_,?_⟩
    · filter_upwards [((integrable_prod_iff h0.aestronglyMeasurable).1 h0).1] with z hz
      exact hz.mul_const (F z)
    · simp_rw [hNorm]
      exact hUsed.norm.const_mul c
  have hg (z:(S→ℝ)×(U→ℝ)):g z=f (E z):=by
    unfold g f
    rw [hKeep]
  have hf:Integrable f:=(hp.integrable_comp_emb E.measurableEmbedding).1
    (hG.congr (Filter.Eventually.of_forall hg))
  refine ⟨hf,?_⟩
  change (∫z,f z)=∫z,p z*F z
  have he:(∫z,f z)=(∫z,g z ∂volume.prod volume):=by
    simp_rw [hg]
    exact (hp.integral_comp' f).symm
  rw [he,integral_prod _ hG]
  apply integral_congr_ae
  filter_upwards [] with z
  change (∫u:U→ℝ,d (E (z,u))*F z)=p z*F z
  simp only [hE]
  rw [integral_mul_const]
  congr 1
  exact actualOldNativeOriginalJoinedDensityUsed432 C hC S y hy β hβ z
end
end XuGap
#print axioms XuGap.actualOldNativeJoinedDensityUsedIntegral432
