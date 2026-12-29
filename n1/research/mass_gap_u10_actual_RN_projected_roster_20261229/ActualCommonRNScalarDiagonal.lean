import XuGap.ActualCommonRNScalarRestriction
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

theorem actualRNScalarRestrict_normsq (c:Lp ℂ 2 (actualCommonCenterMeasure p P))
    (B:Set Λ) (hB:MeasurableSet B):
    ‖actualRNScalarRestrict p P c B hB‖^2=
      ∫ l in B,‖c l‖^2 ∂actualCommonCenterMeasure p P:=by
  let d:=actualRNScalarRestrict p P c B hB
  have hd:⇑d=ᵐ[actualCommonCenterMeasure p P] B.indicator c:=MemLp.coeFn_toLp _
  change ‖d‖^2=_
  have hr:‖d‖^2=(⟪d,d⟫_ℂ).re:=(inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
  rw [hr,L2.inner_def]
  have hRe:=integral_re (L2.integrable_inner (𝕜:=ℂ) d d)
  change (∫ l,(⟪d l,d l⟫_ℂ).re ∂actualCommonCenterMeasure p P)=(∫ l,⟪d l,d l⟫_ℂ ∂actualCommonCenterMeasure p P).re at hRe
  rw [←hRe]
  have he:(fun l=>(⟪d l,d l⟫_ℂ).re)=ᵐ[actualCommonCenterMeasure p P]
      B.indicator (fun l=>‖c l‖^2):=by
    filter_upwards [hd] with l h
    rw [show (⟪d l,d l⟫_ℂ).re=‖d l‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) (d l),h]
    by_cases hl:l∈B <;> simp [hl]
  rw [integral_congr_ae he,integral_indicator hB]

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)

include hDense hGround hTrans hP in
/-- The actual scalar ground coefficient also exhausts the full diagonal
RN norm. Together with mixed density this is the exact rank-one
fiber Gram relation for an arbitrary original ground vector. -/
theorem actualRNScalarGround_diagonal (c:Lp ℂ 2 (actualCommonCenterMeasure p P)):
    actualCommonCentralRN p P (actualRNScalarGroundMap p P c)=ᵐ[actualCommonCenterMeasure p P]
      (fun l=>‖c l‖^2):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (actualCommonCentralRN_integrable p P _) ((Lp.memLp c).integrable_norm_pow (by norm_num))
  intro B hB _
  rw [actualCommonCentralRN_read p P hDense hGround hTrans _ B hB,
    actualRNScalarGround_restrict p P hDense hGround hTrans hP c B hB]
  have hn:= (actualRNScalarGroundIso p P).norm_map (actualRNScalarRestrict p P c B hB)
  change ‖actualRNScalarGroundMap p P (actualRNScalarRestrict p P c B hB)‖=_
    at hn
  rw [hn,actualRNScalarRestrict_normsq p P c B hB]

include hDense hGround hTrans hP in
/-- Concrete actual Eq12 source for each projected original word on the
same μ: both mixed and diagonal RN Gram entries of E w are those of
one scalar coefficient multiplying Ω. -/
theorem actualRNProjectedWord_rankOneGram (v:H):
    ∃ c:Lp ℂ 2 (actualCommonCenterMeasure p P),
      actualRNScalarGroundMap p P c=S.cut 0 v ∧
      (actualCommonCentralRNGram p P (F.vacuum:H) (S.cut 0 v)=ᵐ[actualCommonCenterMeasure p P] c) ∧
      (actualCommonCentralRN p P (S.cut 0 v)=ᵐ[actualCommonCenterMeasure p P] fun l=>‖c l‖^2):=by
  obtain ⟨c,hc⟩:=actualRNScalarGround_projectedWord p P hDense hGround hTrans hP v
  refine ⟨c,hc,?_,?_⟩
  · rw [←hc]
    exact actualRNScalarGround_mixed p P hDense hGround hTrans c
  · rw [←hc]
    exact actualRNScalarGround_diagonal p P hDense hGround hTrans hP c

#print axioms XuGap.actualRNScalarRestrict_normsq
#print axioms XuGap.actualRNScalarGround_diagonal
#print axioms XuGap.actualRNProjectedWord_rankOneGram
end XuGap
