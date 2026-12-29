import XuGap.ActualCommonRNSimpleDense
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

include hDense hGround hTrans in
/-- The true central spectral projection of the original Ω has precisely
indicator B as its RN complex matrix coefficient against Ω. -/
theorem actualRNProjectionVacuum (B:Set Λ) (hB:MeasurableSet B):
    actualCommonCentralRNGram p P (F.vacuum:H) (p B F.vacuum)=ᵐ[actualCommonCenterMeasure p P]
      B.indicator (fun _=>1):=by
  letI:=actualCommonCenterMeasure_probability p P
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonCentralRNGram_integrable p P _ _)
    ((integrable_const (1:ℂ)).indicator hB)
  intro A hA _
  rw [actualCommonCentralRNGram_read p P hDense hGround hTrans _ _ A hA]
  have hinner:⟪p A F.vacuum,p A (p B F.vacuum)⟫_ℂ=
      ⟪p (A∩B) F.vacuum,p (A∩B) F.vacuum⟫_ℂ:=by
    rw [←ContinuousLinearMap.mul_apply,P.meet _ _ hA hB,
      ←ContinuousLinearMap.adjoint_inner_right,P.adjoint _ hA,←ContinuousLinearMap.mul_apply,
      P.meet _ _ hA (hA.inter hB),←inter_assoc,inter_self,
      actualCentralProjectionMatrix (p (A∩B)) (P.adjoint _ (hA.inter hB)) (by rw [P.meet _ _ (hA.inter hB) (hA.inter hB),inter_self])]
  rw [hinner,inner_self_eq_norm_sq_to_K,integral_indicator_const _ hB,Complex.real_smul,mul_one,
    measureReal_restrict_apply hB,inter_comm B A,measureReal_def,actualCommonCenterMeasure_apply _ _ _ (hA.inter hB),
    actualCommonCentralWeight,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [Complex.ofReal_pow]
  rfl

include hDense hGround hTrans in
/-- The true projected original vacuum diagonal density is the same
indicator, not a new scalar field or independently normalized vacuum. -/
theorem actualRNProjectionVacuumNorm (B:Set Λ) (hB:MeasurableSet B):
    actualCommonCentralRN p P (p B F.vacuum)=ᵐ[actualCommonCenterMeasure p P]
      B.indicator (fun _=>1):=by
  letI:=actualCommonCenterMeasure_probability p P
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (actualCommonCentralRN_integrable p P _)
    ((integrable_const (1:ℝ)).indicator hB)
  intro A hA _
  rw [actualCommonCentralRN_read p P hDense hGround hTrans _ A hA,
    ←ContinuousLinearMap.mul_apply,P.meet _ _ hA hB,
    integral_indicator_const _ hB,smul_eq_mul,mul_one,
    measureReal_restrict_apply hB,inter_comm B A,measureReal_def,actualCommonCenterMeasure_apply _ _ _ (hA.inter hB),
    actualCommonCentralWeight,ENNReal.toReal_ofReal (sq_nonneg _)]

#print axioms XuGap.actualRNProjectionVacuum
#print axioms XuGap.actualRNProjectionVacuumNorm
end XuGap
