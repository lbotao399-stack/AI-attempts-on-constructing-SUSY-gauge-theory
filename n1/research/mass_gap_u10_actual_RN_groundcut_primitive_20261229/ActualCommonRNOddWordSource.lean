import XuGap.ActualCommonRNProjectedRoster
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include P hDense hGround hTrans in
/-- Exact same-history localized two/adjoint-word matrix identity from
original graph commutation, no presumed disintegrated field action. -/
theorem actualRNWordPair_read (l:List (ActualGroundAtom F)) (B:Set Λ) (hB:MeasurableSet B):
    ⟪p B F.vacuum,p B (actualGroundAtomCorner (l.reverse.map ActualGroundAtom.back++l) F.vacuum)⟫_ℂ=
      ⟪p B (actualGroundAtomColumn l F.vacuum),p B (actualGroundAtomColumn l F.vacuum)⟫_ℂ:=by
  let q:=l.reverse.map ActualGroundAtom.back++l
  let η:=(S.input 0).includeBand (p B F.vacuum)
  have hX:=P.graph B hB
  have hη:(η:H)=p B F.vacuum:=actualCommonGraph_groundImage hDense hGround hTrans _ hX
  have hc:=actualRNScalarGround_cutComm p P hDense hGround hTrans B hB
  change ⟪p B F.vacuum,p B (actualGroundAtomCorner q F.vacuum)⟫_ℂ=_
  rw [actualGroundAtomCorner_apply,←ContinuousLinearMap.mul_apply,hc.eq,ContinuousLinearMap.mul_apply,
    ←actualGroundAtomColumn_apply,
    actualCommonGraph_atomColumn hDense hGround hTrans (p B) hX q,
    actualCommonGraph_atomColumn hDense hGround hTrans (p B) hX l,
    actualGroundAtomColumn_apply,actualGroundAtomColumn_apply,
    ←(S.cut_band 0).hermitian,actualCommonGraph_groundImage hDense hGround hTrans _ hX,
    ←hη]
  have hη':(S.input 0).includeBand (η:H)=η:=by
    apply Subtype.ext
    change S.cut 0 (η:H)=(η:H)
    rw [hη,actualCommonGraph_groundImage hDense hGround hTrans _ hX]
  rw [hη']
  change ⟪(η:H),(actualGroundAtomAct q η:H)⟫_ℂ=
    ⟪(actualGroundAtomAct l η:H),(actualGroundAtomAct l η:H)⟫_ℂ
  unfold q
  rw [actualGroundAtomAct_append,actualGroundAtomBack_reverse]
  exact (actualGroundAtom_formal l (actualGroundAtomAct l η) η).symm

include hDense hGround hTrans in
/-- Actual squared norm of a compact physical word has RN scalar equal
to the original E-compressed adjoint-word mixed Gram density. This is
the exact central-source identity behind the original odd variance. -/
theorem actualRNWordNorm_mixed (l:List (ActualGroundAtom F)):
    actualCommonCentralRNGram p P (F.vacuum:H)
      (actualGroundAtomCorner (l.reverse.map ActualGroundAtom.back++l) F.vacuum)=ᵐ[actualCommonCenterMeasure p P]
      (fun x=>(actualCommonCentralRN p P (actualGroundAtomColumn l F.vacuum) x:ℂ)):=by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonCentralRNGram_integrable p P _ _)
    (actualCommonCentralRN_integrable p P _).ofReal
  intro B hB _
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ B hB,actualRNWordPair_read p P hDense hGround hTrans l B hB]
  have hcast:=integral_complex_ofReal (μ:=(actualCommonCenterMeasure p P).restrict B)
    (f:=actualCommonCentralRN p P (actualGroundAtomColumn l F.vacuum))
  calc
    _ = (‖p B (actualGroundAtomColumn l F.vacuum)‖^2:ℂ) := inner_self_eq_norm_sq_to_K _
    _ = (∫ x in B,actualCommonCentralRN p P (actualGroundAtomColumn l F.vacuum) x ∂actualCommonCenterMeasure p P:ℝ) := by
      rw [actualCommonCentralRN_read p P hDense hGround hTrans _ B hB,Complex.ofReal_pow]
    _ = _ := hcast.symm

#print axioms XuGap.actualRNWordPair_read
#print axioms XuGap.actualRNWordNorm_mixed
end XuGap
