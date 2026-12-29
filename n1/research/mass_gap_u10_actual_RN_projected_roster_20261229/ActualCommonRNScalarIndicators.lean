import XuGap.ActualCommonRNSimpleCompletion
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)

def actualRNScalarIndicator (A:{A:Set Λ // MeasurableSet A}):
    Lp ℂ 2 (actualCommonCenterMeasure p P):=by
  letI:=actualCommonCenterMeasure_probability p P
  exact indicatorConstLp 2 A.property (measure_ne_top _ _) 1

/-- The actual scalar L² indicator has exactly the same Gram matrix as
the literal original projected Ω. This uses the same probability μ. -/
theorem actualRNScalarIndicator_read (A B:{A:Set Λ // MeasurableSet A}):
    ⟪actualRNScalarIndicator p P A,actualRNScalarIndicator p P B⟫_ℂ=
      ⟪p A F.vacuum,p B F.vacuum⟫_ℂ:=by
  letI:=actualCommonCenterMeasure_probability p P
  unfold actualRNScalarIndicator
  rw [L2.inner_indicatorConstLp_one]
  have h:(⇑(indicatorConstLp (μ:=actualCommonCenterMeasure p P) 2 B.property (measure_ne_top _ _) (1:ℂ)))=ᵐ[actualCommonCenterMeasure p P] (↑B:Set Λ).indicator (fun _=>1):=indicatorConstLp_coeFn
  rw [integral_congr_ae (ae_restrict_of_ae h),integral_indicator_const _ B.property,
    Complex.real_smul,mul_one,measureReal_restrict_apply B.property,inter_comm B.val A.val,
    measureReal_def,actualCommonCenterMeasure_apply _ _ _ (A.property.inter B.property),
    actualCommonCentralWeight,ENNReal.toReal_ofReal (sq_nonneg _),
    ←ContinuousLinearMap.adjoint_inner_right,P.adjoint _ A.property,
    ←ContinuousLinearMap.mul_apply,P.meet _ _ A.property B.property,
    ←actualCentralProjectionMatrix (p ((↑A)∩(↑B))) (P.adjoint _ (A.property.inter B.property))
      (by rw [P.meet _ _ (A.property.inter B.property) (A.property.inter B.property),inter_self]),
    inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

def actualRNScalarEval:({A:Set Λ // MeasurableSet A}→₀ℂ)→ₗ[ℂ] Lp ℂ 2 (actualCommonCenterMeasure p P):=
  Finsupp.linearCombination ℂ (actualRNScalarIndicator p P)

def actualRNGroundEval:({A:Set Λ // MeasurableSet A}→₀ℂ)→ₗ[ℂ] H:=
  Finsupp.linearCombination ℂ (fun A=>p A F.vacuum)

theorem actualRNScalarGround_gram (a b:{A:Set Λ // MeasurableSet A}→₀ℂ):
    ⟪actualRNScalarEval p P a,actualRNScalarEval p P b⟫_ℂ=
      ⟪actualRNGroundEval (F:=F) p a,actualRNGroundEval (F:=F) p b⟫_ℂ:=by
  simp only [actualRNScalarEval,actualRNGroundEval,Finsupp.linearCombination_apply,Finsupp.sum,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,actualRNScalarIndicator_read]

theorem actualRNScalarGround_norm (a:{A:Set Λ // MeasurableSet A}→₀ℂ):
    ‖actualRNScalarEval p P a‖=‖actualRNGroundEval (F:=F) p a‖:=by
  have h:=congrArg Complex.re (actualRNScalarGround_gram p P a a)
  have h1:(⟪actualRNScalarEval p P a,actualRNScalarEval p P a⟫_ℂ).re=‖actualRNScalarEval p P a‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) _
  have h2:(⟪actualRNGroundEval (F:=F) p a,actualRNGroundEval (F:=F) p a⟫_ℂ).re=‖actualRNGroundEval (F:=F) p a‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [h1,h2] at h
  nlinarith [norm_nonneg (actualRNScalarEval p P a),norm_nonneg (actualRNGroundEval (F:=F) p a)]

#print axioms XuGap.actualRNScalarIndicator_read
#print axioms XuGap.actualRNScalarGround_gram
#print axioms XuGap.actualRNScalarGround_norm
end XuGap
