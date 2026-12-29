import XuGap.ActualCommonRNScalarGround
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

theorem actualRNScalarGroundMap_indicator (A:{A:Set Λ // MeasurableSet A}):
    actualRNScalarGroundMap p P (actualRNScalarIndicator p P A)=p A F.vacuum:=by
  have h:=actualRNScalarGroundMap_read p P (Finsupp.single A 1)
  simpa [actualRNScalarEval,actualRNGroundEval,Finsupp.linearCombination_single] using h

variable (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include hDense hGround hTrans in
/-- The unique actual scalar L² coefficient of any ground image is the
same original Ω mixed RN Gram density, not an independent function. -/
theorem actualRNScalarGround_mixed (c:Lp ℂ 2 (actualCommonCenterMeasure p P)):
    actualCommonCentralRNGram p P (F.vacuum:H) (actualRNScalarGroundMap p P c)=ᵐ[actualCommonCenterMeasure p P] c:=by
  letI:=actualCommonCenterMeasure_probability p P
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonCentralRNGram_integrable p P _ _)
    ((Lp.memLp c).integrable (by norm_num))
  intro A hA _
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    actualCentralProjectionMatrix (p A) (P.adjoint _ hA) (by rw [P.meet _ _ hA hA,inter_self]),
    ←ContinuousLinearMap.adjoint_inner_left,P.adjoint _ hA,
    ←actualRNScalarGroundMap_indicator p P ⟨A,hA⟩]
  have he:= (actualRNScalarGroundIso p P).inner_map_map (actualRNScalarIndicator p P ⟨A,hA⟩) c
  change ⟪actualRNScalarGroundMap p P (actualRNScalarIndicator p P ⟨A,hA⟩),actualRNScalarGroundMap p P c⟫_ℂ=
    ⟪actualRNScalarIndicator p P ⟨A,hA⟩,c⟫_ℂ at he
  rw [he]
  exact L2.inner_indicatorConstLp_one hA (measure_ne_top _ _) c

#print axioms XuGap.actualRNScalarGroundMap_indicator
#print axioms XuGap.actualRNScalarGround_mixed
end XuGap
