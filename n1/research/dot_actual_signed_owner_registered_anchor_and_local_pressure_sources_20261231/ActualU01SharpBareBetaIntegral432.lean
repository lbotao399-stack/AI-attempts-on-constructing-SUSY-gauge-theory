import ActualU01SharpBareBetaDominated432
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual original real sharp cutoff vacuum differentiated
with respect to literal bare β on ONE physical Haar measure.
Uses the complete actual derivative envelope, fixed threshold
and actual original undivided vacuum. Finite volume only;
source-only. -/
namespace XuGap
open MeasureTheory Filter Set
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
open scoped BigOperators
noncomputable section

def actualU01SharpBareBetaIntegral432
    (r:ActualU1FiniteRegulator)(η z b:ℝ):ℝ:=
  ∫U:r.gaugeConfig,actualU01SharpBareBetaDensity432 r η z b U
    ∂linkMeasure r.geometry.n

theorem actualU01SharpBareBetaIntegralAtBase432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    actualU01SharpBareBetaIntegral432 r η z r.beta=
      ∫U:r.gaugeConfig,actualU01SharpRealVacuumIntegrand432 r η z U
        ∂linkMeasure r.geometry.n:=by
  unfold actualU01SharpBareBetaIntegral432
  simp [actualU01SharpBareBetaDensity432]

theorem actualU01SharpBareBetaIntegralPositive432
    (r:ActualU1FiniteRegulator)(η z:ℝ)(hη:0<η)(hz:0≤z):
    0<actualU01SharpBareBetaIntegral432 r η z r.beta:=by
  rw [actualU01SharpBareBetaIntegralAtBase432]
  exact actualU01SharpRealVacuumIntegralPositive432 r η z hη hz

theorem actualU01SharpBareBetaIntegralDerivative432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    HasDerivAt (actualU01SharpBareBetaIntegral432 r η z)
      (∫U:r.gaugeConfig,
        actualU01BareTraceAction432 U*actualU01SharpBareBetaDensity432 r η z r.beta U
        ∂linkMeasure r.geometry.n) r.beta:=by
  let F:=actualU01SharpBareBetaDensity432 r η z
  let F':ℝ→r.gaugeConfig→ℝ:=fun b U=>actualU01BareTraceAction432 U*F b U
  have h0:Integrable (F r.beta) (linkMeasure r.geometry.n):=by
    simpa [F,actualU01SharpBareBetaDensity432] using
      actualU01SharpRealVacuumIntegrable432 r η z
  have hm(b:ℝ):AEStronglyMeasurable (F b) (linkMeasure r.geometry.n):=
    (actualU01SharpBareBetaMeasurable432 r η z b).1
  have hm':AEStronglyMeasurable (F' r.beta) (linkMeasure r.geometry.n):=
    (actualU01SharpBareBetaMeasurable432 r η z r.beta).2
  obtain ⟨B,hB,hbound⟩:=actualU01SharpBareBetaHasDominatingDerivative432 r η z
  have hB':∀ᵐU∂linkMeasure r.geometry.n,∀b∈Metric.ball r.beta 1,‖F' b U‖≤B U:=by
    filter_upwards [] with U
    intro b hb
    exact hbound b (by simpa [Real.dist_eq] using hb) U
  have hd:∀ᵐU∂linkMeasure r.geometry.n,∀b∈Metric.ball r.beta 1,
      HasDerivAt (fun x=>F x U) (F' b U) b:=
    Filter.Eventually.of_forall (fun U b _=>actualU01SharpBareBetaDensityDerivative432 r η z b U)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds _ zero_lt_one) (Filter.Eventually.of_forall hm)
    h0 hm' hB' hB hd).2

theorem actualU01SharpBareBetaTraceIntegrable432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    Integrable (fun U:r.gaugeConfig=>actualU01BareTraceAction432 U*
      actualU01SharpBareBetaDensity432 r η z r.beta U) (linkMeasure r.geometry.n):=by
  obtain ⟨B,hB,hbound⟩:=actualU01SharpBareBetaHasDominatingDerivative432 r η z
  apply hB.mono' (actualU01SharpBareBetaMeasurable432 r η z r.beta).2
  exact Filter.Eventually.of_forall (hbound r.beta (by simp))

theorem actualU01SharpBareBetaChordIntegrable432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    Integrable (fun U:r.gaugeConfig=>actualU01BarePositiveChordSum432 U*
      actualU01SharpBareBetaDensity432 r η z r.beta U) (linkMeasure r.geometry.n):=by
  have h0:Integrable (actualU01SharpBareBetaDensity432 r η z r.beta)
      (linkMeasure r.geometry.n):=by
    simpa [actualU01SharpBareBetaDensity432] using
      actualU01SharpRealVacuumIntegrable432 r η z
  have h1:Integrable (fun U:r.gaugeConfig=>
      (6*(Fintype.card (Site r.geometry.n):ℝ))*actualU01SharpBareBetaDensity432 r η z r.beta U-
      actualU01BareTraceAction432 U*actualU01SharpBareBetaDensity432 r η z r.beta U)
      (linkMeasure r.geometry.n):=
    h0.const_mul _ |>.sub (actualU01SharpBareBetaTraceIntegrable432 r η z)
  have he:∀U:r.gaugeConfig,actualU01BarePositiveChordSum432 U*
      actualU01SharpBareBetaDensity432 r η z r.beta U=
      2*((6*(Fintype.card (Site r.geometry.n):ℝ))*actualU01SharpBareBetaDensity432 r η z r.beta U-
      actualU01BareTraceAction432 U*actualU01SharpBareBetaDensity432 r η z r.beta U):=by
    intro U
    rw [actualU01BareTraceChord432]
    ring
  simp_rw [he]
  exact h1.const_mul 2

/-- Normalized true sum of the actual positive physical
plaquette chord² values, not a separately fitted observable. -/
def actualU01SharpBareBetaChordExpectation432
    (r:ActualU1FiniteRegulator)(η z:ℝ):ℝ:=
  (∫U:r.gaugeConfig,actualU01BarePositiveChordSum432 U*
      actualU01SharpBareBetaDensity432 r η z r.beta U ∂linkMeasure r.geometry.n)/
    actualU01SharpBareBetaIntegral432 r η z r.beta

theorem actualU01SharpBareBetaLogDerivative432
    (r:ActualU1FiniteRegulator)(η z:ℝ)(hη:0<η)(hz:0≤z):
    HasDerivAt (fun b=>Real.log (actualU01SharpBareBetaIntegral432 r η z b))
      (6*(Fintype.card (Site r.geometry.n):ℝ)-
        actualU01SharpBareBetaChordExpectation432 r η z/2) r.beta:=by
  have hZ:=actualU01SharpBareBetaIntegralPositive432 r η z hη hz
  have hD:HasDerivAt (fun b=>Real.log (actualU01SharpBareBetaIntegral432 r η z b))
      ((∫U:r.gaugeConfig,
        actualU01BareTraceAction432 U*actualU01SharpBareBetaDensity432 r η z r.beta U
          ∂linkMeasure r.geometry.n)/actualU01SharpBareBetaIntegral432 r η z r.beta) r.beta:=
    (actualU01SharpBareBetaIntegralDerivative432 r η z).log hZ.ne'
  have h0:Integrable (actualU01SharpBareBetaDensity432 r η z r.beta)
      (linkMeasure r.geometry.n):=by
    simpa [actualU01SharpBareBetaDensity432] using
      actualU01SharpRealVacuumIntegrable432 r η z
  have he:∀U:r.gaugeConfig,
    actualU01BareTraceAction432 U*actualU01SharpBareBetaDensity432 r η z r.beta U=
      (6*(Fintype.card (Site r.geometry.n):ℝ))*actualU01SharpBareBetaDensity432 r η z r.beta U-
      (1/2:ℝ)*(actualU01BarePositiveChordSum432 U*actualU01SharpBareBetaDensity432 r η z r.beta U):=by
    intro U
    rw [actualU01BareTraceChord432]
    ring
  simp_rw [he] at hD
  rw [integral_sub (h0.const_mul _)
    ((actualU01SharpBareBetaChordIntegrable432 r η z).const_mul _),
    integral_const_mul,integral_const_mul] at hD
  change HasDerivAt _ ((6*(Fintype.card (Site r.geometry.n):ℝ)*
    actualU01SharpBareBetaIntegral432 r η z r.beta-
    (1/2:ℝ)*(∫U:r.gaugeConfig,actualU01BarePositiveChordSum432 U*
      actualU01SharpBareBetaDensity432 r η z r.beta U ∂linkMeasure r.geometry.n))/
      actualU01SharpBareBetaIntegral432 r η z r.beta) r.beta at hD
  convert hD using 1
  unfold actualU01SharpBareBetaChordExpectation432
  field_simp [hZ.ne']
  ring

/-- Exact difference of two actual normalized log derivatives
on the same original β and physical period. The extensive
flat 6V term cancels without division by any Pfaffian. -/
theorem actualU01SharpBareBetaLogRatioDerivative432
    (r:ActualU1FiniteRegulator)(η:ℝ)(hη:0<η):
    HasDerivAt (fun b=>Real.log (actualU01SharpBareBetaIntegral432 r η 0 b)-
      Real.log (actualU01SharpBareBetaIntegral432 r η 1 b))
      (-(actualU01SharpBareBetaChordExpectation432 r η 0-
        actualU01SharpBareBetaChordExpectation432 r η 1)/2) r.beta:=by
  have h:=(actualU01SharpBareBetaLogDerivative432 r η 0 hη (by norm_num)).sub
    (actualU01SharpBareBetaLogDerivative432 r η 1 hη (by norm_num))
  convert h using 1
  ring

end
end XuGap
