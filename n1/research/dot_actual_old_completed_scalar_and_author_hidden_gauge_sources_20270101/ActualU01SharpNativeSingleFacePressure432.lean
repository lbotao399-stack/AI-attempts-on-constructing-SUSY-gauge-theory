import ActualU01SharpNativePhysicalFaceTest432

/-! Exact single physical face probability from actual
positive original count Jensen, with all-AP cubic-period
symmetry. No pressure estimate is assumed. The 6V factor
is exactly the TRUE sorted positive face count, not the
number of auxiliary read labels. Source-only. -/
noncomputable section
namespace XuGap
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators

theorem actualU01SharpFailureFunctionalOne432
    (r:ActualU1FiniteRegulator)(η:ℝ)(p:OldPlaquetteIndex r.geometry.n):
    actualU01SharpFailureFunctional432 r η 1 p=
      (∫U:r.gaugeConfig,if p∈actualOldStartupFailed432 η U then
          actualU01SharpVacuumDensity432 r U else 0 ∂linkMeasure r.geometry.n)/
        (actualU01SharpRealZ432 r η 1:ℂ):=by
  have hZ:actualOldSharpComplexIntegral432 η (actualU01SharpVacuumDensity432 r) 1=
      (actualU01SharpRealZ432 r η 1:ℂ):=by
    unfold actualU01SharpRealZ432
    rw [actualU01SharpBareBetaIntegralAtBase432,←actualU01SharpRealVacuumIntegralCast432]
  by_cases h:p.2.1<p.2.2
  · simp only [actualU01SharpFailureFunctional432,h,if_true,
      actualU01SharpFaceTestFunctional432,hZ,actualOldSharpComplexIntegral432,one_pow,mul_one]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with U
    by_cases hbad:p∈actualOldStartupFailed432 η U
    · have hb:η<actualOldNativeFaceChord432 U p.1 p.2.1 p.2.2:=by
        simpa [actualOldStartupFailed432,h,actualOldNativeFaceChord432] using hbad
      simp [hbad,hb]
    · have hb:¬η<actualOldNativeFaceChord432 U p.1 p.2.1 p.2.2:=by
        simpa [actualOldStartupFailed432,h,actualOldNativeFaceChord432] using hbad
      simp [hbad,hb]
  · have he:∀U:r.gaugeConfig,p∉actualOldStartupFailed432 η U:=by
      intro U
      simp [actualOldStartupFailed432,h]
    simp [actualU01SharpFailureFunctional432,h,he]

theorem actualU01SharpFailureTotalMean432(r:ActualU1FiniteRegulator)(η:ℝ):
    ∑p:OldPlaquetteIndex r.geometry.n,actualU01SharpFailureFunctional432 r η 1 p=
      (actualU01SharpCountMean432 r η:ℂ):=by
  simp_rw [actualU01SharpFailureFunctionalOne432]
  rw [←Finset.sum_div,←integral_finsetSum _ (fun p _=>by
    have h:Integrable (({U:r.gaugeConfig|p∈actualOldStartupFailed432 η U}).indicator
      (actualU01SharpVacuumDensity432 r)) (linkMeasure r.geometry.n):=
      (actualU01SharpVacuumIntegrable432 r).indicator (actualOldSharpPhysicalFailedFaceBorel432 η p)
    convert h using 1
    funext U
    by_cases hbad:p∈actualOldStartupFailed432 η U <;> simp [hbad,Set.indicator])]
  rw [actualU01SharpCountMeanIntegral432]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with U
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  congr 1
  have he:(Finset.univ.filter fun p:OldPlaquetteIndex r.geometry.n=>p∈actualOldStartupFailed432 η U)=
      actualOldStartupFailed432 η U:=by ext p;simp
  rw [he]

theorem actualU01SharpSingleFaceMean432
    (r:ActualU1FiniteRegulator)(η:ℝ)(p:OldPlaquetteIndex r.geometry.n)(hp:p.2.1<p.2.2):
    (actualU01SharpCountMean432 r η:ℂ)=
      (6*(Fintype.card (Site r.geometry.n):ℂ))*actualU01SharpFailureFunctional432 r η 1 p:=by
  rw [←actualU01SharpFailureTotalMean432]
  simp only [Fintype.sum_prod_type]
  have hterm(x:Site r.geometry.n)(i j:Fin 4):
      actualU01SharpFailureFunctional432 r η 1 (x,i,j)=
        if i<j then actualU01SharpFailureFunctional432 r η 1 p else 0:=by
    by_cases h:i<j
    · simp only [h,if_true]
      exact actualU01SharpFailureAllPositiveFaces432 r η 1 (x,i,j) p h hp
    · simp [actualU01SharpFailureFunctional432,h]
  simp_rw [hterm]
  norm_num [Fin.sum_univ_four]
  ring

theorem actualU01SharpSingleFacePressure432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η)(p:OldPlaquetteIndex r.geometry.n)
    (hp:p.2.1<p.2.2):
    Real.log (3/2)*(6*(Fintype.card (Site r.geometry.n):ℝ))*
      (actualU01SharpFailureFunctional432 r η 1 p).re≤
      Real.log (actualU01SharpRealZ432 r η (3/2))-
        Real.log (actualU01SharpRealZ432 r η 1):=by
  have h:=actualU01SharpSingleFaceMean432 r η p hp
  have hr:=congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,Complex.ofNat_re,Complex.ofNat_im,zero_mul,mul_zero,sub_zero] at hr
  have hj:=actualU01SharpCountPressureThreeHalves432 r η hη
  rw [hr] at hj
  simpa [mul_assoc] using hj

end XuGap
