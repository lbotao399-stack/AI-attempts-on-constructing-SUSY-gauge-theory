import ActualU01SharpBareBetaIntegral432

/-! Exact original positive sharp count polynomial and
pressure Jensen bound. All coefficients are integrals
of SAME undivided original real U02 vacuum weight on
true physical failed-count events. No source/Pf division
or new probability. The finite convex proof uses only
exp x≥1+x. Source-only, no all-depth pressure estimate. -/
namespace XuGap
open MeasureTheory ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section

def actualU01SharpRealCountCoeff432
    (r:ActualU1FiniteRegulator)(η:ℝ)
    (j:ActualOldSharpCountIndex432 r.geometry.n):ℝ:=
  ∫U:r.gaugeConfig,if actualOldSharpCount432 η U=j then OriginalMeasure.weight r U else 0
    ∂linkMeasure r.geometry.n

theorem actualU01SharpRealCountCoeffNonneg432
    (r:ActualU1FiniteRegulator)(η:ℝ)(j:ActualOldSharpCountIndex432 r.geometry.n):
    0≤actualU01SharpRealCountCoeff432 r η j:=by
  apply integral_nonneg
  intro U
  split
  · exact OriginalMeasure.weight_nonneg r U
  · norm_num

theorem actualU01SharpRealCountCoeffCast432
    (r:ActualU1FiniteRegulator)(η:ℝ)(j:ActualOldSharpCountIndex432 r.geometry.n):
    (actualU01SharpRealCountCoeff432 r η j:ℂ)=
      actualOldSharpCountCoeff432 η (actualU01SharpVacuumDensity432 r) j:=by
  unfold actualU01SharpRealCountCoeff432 actualOldSharpCountCoeff432
  rw [←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with U
  by_cases h:actualOldSharpCount432 η U=j
  · simp [h,OriginalMeasure.weight_cast,actualU01SharpVacuumDensity432]
  · simp [h]

def actualU01SharpRealZ432(r:ActualU1FiniteRegulator)(η z:ℝ):ℝ:=
  actualU01SharpBareBetaIntegral432 r η z r.beta

theorem actualU01SharpRealZPolynomial432(r:ActualU1FiniteRegulator)(η z:ℝ):
    actualU01SharpRealZ432 r η z=
      ∑j:ActualOldSharpCountIndex432 r.geometry.n,z^j.val*actualU01SharpRealCountCoeff432 r η j:=by
  apply Complex.ofReal_injective
  unfold actualU01SharpRealZ432
  rw [actualU01SharpBareBetaIntegralAtBase432,←actualU01SharpRealVacuumIntegralCast432,
    actualOldSharpComplexPolynomial432 η _ (actualU01SharpVacuumIntegrable432 r)
      (actualOldSharpPhysicalCountPartBorel432 η)]
  push_cast
  simp_rw [actualU01SharpRealCountCoeffCast432]

theorem actualU01SharpRealZPositive432(r:ActualU1FiniteRegulator)(η z:ℝ)
    (hη:0<η)(hz:0≤z):0<actualU01SharpRealZ432 r η z:=
  actualU01SharpBareBetaIntegralPositive432 r η z hη hz

/-- The actual discrete law of the true failed-face count,
obtained from the SAME original actual Z(1). -/
def actualU01SharpCountProbability432
    (r:ActualU1FiniteRegulator)(η:ℝ)(j:ActualOldSharpCountIndex432 r.geometry.n):ℝ:=
  actualU01SharpRealCountCoeff432 r η j/actualU01SharpRealZ432 r η 1

theorem actualU01SharpCountProbabilityNonneg432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η)(j:ActualOldSharpCountIndex432 r.geometry.n):
    0≤actualU01SharpCountProbability432 r η j:=
  div_nonneg (actualU01SharpRealCountCoeffNonneg432 r η j)
    (actualU01SharpRealZPositive432 r η 1 hη zero_le_one).le

theorem actualU01SharpCountProbabilityUnit432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η):
    ∑j:ActualOldSharpCountIndex432 r.geometry.n,actualU01SharpCountProbability432 r η j=1:=by
  have he:actualU01SharpRealZ432 r η 1=
      ∑j:ActualOldSharpCountIndex432 r.geometry.n,actualU01SharpRealCountCoeff432 r η j:=by
    simpa using actualU01SharpRealZPolynomial432 r η 1
  unfold actualU01SharpCountProbability432
  rw [←Finset.sum_div,←he,div_self (actualU01SharpRealZPositive432 r η 1 hη zero_le_one).ne']

def actualU01SharpCountMean432(r:ActualU1FiniteRegulator)(η:ℝ):ℝ:=
  ∑j:ActualOldSharpCountIndex432 r.geometry.n,
    actualU01SharpCountProbability432 r η j*(j.val:ℝ)

theorem actualU01SharpCountExpPressure432
    (r:ActualU1FiniteRegulator)(η a:ℝ):
    ∑j:ActualOldSharpCountIndex432 r.geometry.n,
      actualU01SharpCountProbability432 r η j*Real.exp (a*(j.val:ℝ))=
        actualU01SharpRealZ432 r η (Real.exp a)/actualU01SharpRealZ432 r η 1:=by
  unfold actualU01SharpCountProbability432
  rw [actualU01SharpRealZPolynomial432,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Real.exp_nat_mul,mul_comm (j.val:ℝ) a]
  ring

/-- Exact finite-volume positive count Jensen receiver.
At a=log(3/2), compare the actual enlarged marker to the
same original Z(1). Mean is a true normalized original
failed-face count. No fine-volume price has been assumed. -/
theorem actualU01SharpCountPressureJensen432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η)(a:ℝ):
    a*actualU01SharpCountMean432 r η≤
      Real.log (actualU01SharpRealZ432 r η (Real.exp a))-
        Real.log (actualU01SharpRealZ432 r η 1):=by
  let μ:=actualU01SharpCountMean432 r η
  let P:=actualU01SharpCountProbability432 r η
  have hP:∑j,P j=1:=actualU01SharpCountProbabilityUnit432 r η hη
  have hp:∀j,0≤P j:=actualU01SharpCountProbabilityNonneg432 r η hη
  have hlin:∑j,P j*(1+a*((j.val:ℝ)-μ))=1:=by
    calc
      _=∑j,(P j+a*(P j*(j.val:ℝ))-a*μ*P j):=by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _=(∑j,P j)+a*(∑j,P j*(j.val:ℝ))-a*μ*(∑j,P j):=by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
      _=1:=by
        rw [hP]
        change 1+a*μ-a*μ*1=1
        ring
  have hsum:1≤∑j,P j*Real.exp (a*((j.val:ℝ)-μ)):=by
    rw [←hlin]
    exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left
      (by simpa [add_comm] using Real.add_one_le_exp (a*((j.val:ℝ)-μ))) (hp j))
  have he:∑j,P j*Real.exp (a*((j.val:ℝ)-μ))=
      (actualU01SharpRealZ432 r η (Real.exp a)/actualU01SharpRealZ432 r η 1)*
        Real.exp (-a*μ):=by
    simp_rw [mul_sub,Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,←mul_assoc,←Finset.sum_mul]
    rw [show (∑j,P j*Real.exp (a*(j.val:ℝ)))=
      actualU01SharpRealZ432 r η (Real.exp a)/actualU01SharpRealZ432 r η 1 from
      actualU01SharpCountExpPressure432 r η a]
    ring
  rw [he] at hsum
  have hratio:Real.exp (a*μ)≤
      actualU01SharpRealZ432 r η (Real.exp a)/actualU01SharpRealZ432 r η 1:=by
    rwa [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at hsum
  have h1:=actualU01SharpRealZPositive432 r η 1 hη zero_le_one
  have h2:=actualU01SharpRealZPositive432 r η (Real.exp a) hη (Real.exp_nonneg _)
  have hh:=Real.log_le_log (Real.exp_pos _) hratio
  rw [Real.log_exp,Real.log_div h2.ne' h1.ne'] at hh
  exact hh


/-- Exact count mean is the normalized original physical
vacuum integral, not a probability on artificial bins. -/
theorem actualU01SharpCountMeanIntegral432
    (r:ActualU1FiniteRegulator)(η:ℝ):
    (actualU01SharpCountMean432 r η:ℂ)=
      (∫U:r.gaugeConfig,actualU01SharpVacuumDensity432 r U*
        ((actualOldStartupFailed432 η U).card:ℂ) ∂linkMeasure r.geometry.n)/
      (actualU01SharpRealZ432 r η 1:ℂ):=by
  have he:=actualOldSharpCountIntegral432 η
    (actualU01SharpVacuumDensity432 r) (actualU01SharpVacuumIntegrable432 r)
    (actualOldSharpPhysicalCountPartBorel432 η) (fun j=>(j.val:ℂ))
  simp only [actualOldSharpCount432] at he
  rw [he]
  unfold actualU01SharpCountMean432 actualU01SharpCountProbability432
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [←actualU01SharpRealCountCoeffCast432]
  ring

/-- Actual fixed larger marker 3/2 price on original count
mean; any pressure bound on this SAME Z ratio can be used,
with no additional volume factor from Jensen. -/
theorem actualU01SharpCountPressureThreeHalves432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η):
    Real.log (3/2)*actualU01SharpCountMean432 r η≤
      Real.log (actualU01SharpRealZ432 r η (3/2))-
        Real.log (actualU01SharpRealZ432 r η 1):=by
  simpa [Real.exp_log (by norm_num:(0:ℝ)<3/2)] using
    actualU01SharpCountPressureJensen432 r η hη (Real.log (3/2))

end
end XuGap
