import XuGap.ActualCommonRNPrimitiveRead
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate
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
  (B:H→L[ℂ]H) (hB:∀ A,MeasurableSet A→Commute (p A) B)

include hDense hGround hTrans hB in
/-- Same actual central PVM and adjoint transfer on the countable original
word roster. No independently chosen fiber adjoint. -/
theorem actualRNPrimitiveAdjoint_ae (w:ℕ→H):
    ∀ᵐ l ∂actualCommonCenterMeasure p P,∀ i j:ℕ,
      actualCommonCentralRNGram p P (B (w i)) (w j) l=
        actualCommonCentralRNGram p P (w i) (ContinuousLinearMap.adjoint B (w j)) l:=by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonCentralRNGram_integrable p P _ _)
    (actualCommonCentralRNGram_integrable p P _ _)
  intro A hA _
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA,
    ←ContinuousLinearMap.mul_apply,(hB A hA).eq,ContinuousLinearMap.mul_apply,
    ←ContinuousLinearMap.adjoint_inner_right]
  have ha:=congrArg ContinuousLinearMap.adjoint (hB A hA).eq
  rw [←ContinuousLinearMap.star_eq_adjoint,←ContinuousLinearMap.star_eq_adjoint,star_mul,star_mul,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,P.adjoint _ hA] at ha
  rw [←ContinuousLinearMap.mul_apply,ha,ContinuousLinearMap.mul_apply]

#print axioms XuGap.actualRNPrimitiveAdjoint_ae
end XuGap
