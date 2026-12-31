import ActualU01SharpBareTraceChord432
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Actual original sharp vacuum β differentiation has a
fixed finite-volume integrable derivative envelope on the
same physical Haar measure, even at z=0. The only changing
factor is exp((β−β0)*T(U)). Source-only. -/
namespace XuGap
open MeasureTheory Set ActualFiniteSU2OverlapU01
  ActualMicroscopicRowsU01
noncomputable section

theorem actualU01SharpBareBetaDerivativeEnvelope432
    (r:ActualU1FiniteRegulator)(η z C:ℝ)(hC:0≤C)
    (hTrace:∀U:r.gaugeConfig,‖actualU01BareTraceAction432 U‖≤C):
    let F:=actualU01SharpBareBetaDensity432 r η z
    let F':=fun b U=>actualU01BareTraceAction432 U*F b U
    let B:=fun U=>C*Real.exp C*‖actualU01SharpRealVacuumIntegrand432 r η z U‖
    Integrable B (linkMeasure r.geometry.n) ∧
    (∀ b:ℝ,|b-r.beta|<1→∀ U:r.gaugeConfig,‖F' b U‖≤B U) ∧
    (∀ b:ℝ,∀ U:r.gaugeConfig,HasDerivAt (fun v=>F v U) (F' b U) b):=by
  intro F F' B
  refine ⟨(actualU01SharpRealVacuumIntegrable432 r η z).norm.const_mul _,?_,?_⟩
  · intro b hb U
    have harg:(b-r.beta)*actualU01BareTraceAction432 U≤C:=by
      calc
        _≤|(b-r.beta)*actualU01BareTraceAction432 U|:=le_abs_self _
        _=|b-r.beta|*‖actualU01BareTraceAction432 U‖:=by rw [abs_mul,Real.norm_eq_abs]
        _≤1*C:=mul_le_mul hb.le (hTrace U) (norm_nonneg _) (by norm_num)
        _=C:=one_mul _
    have hExp:Real.exp ((b-r.beta)*actualU01BareTraceAction432 U)≤Real.exp C:=
      Real.exp_le_exp.mpr harg
    change ‖actualU01BareTraceAction432 U*
      (Real.exp ((b-r.beta)*actualU01BareTraceAction432 U)*
       actualU01SharpRealVacuumIntegrand432 r η z U)‖≤_
    rw [norm_mul,norm_mul,Real.norm_eq_abs (Real.exp ((b-r.beta)*actualU01BareTraceAction432 U)),
      abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hTrace U) hExp
      (Real.exp_nonneg _) hC) (norm_nonneg _)
  · intro b U
    exact actualU01SharpBareBetaDensityDerivative432 r η z b U

/-- Exact original finite physical trace cap exists on compact
actual product Haar. It may grow with n: no uniform physical
volume estimate is claimed, only legitimate differentiation. -/
theorem actualU01SharpBareBetaHasDominatingDerivative432
    (r:ActualU1FiniteRegulator)(η z:ℝ):
    ∃B:r.gaugeConfig→ℝ,Integrable B (linkMeasure r.geometry.n) ∧
      (∀ b:ℝ,|b-r.beta|<1→∀ U:r.gaugeConfig,
        ‖actualU01BareTraceAction432 U*actualU01SharpBareBetaDensity432 r η z b U‖≤B U) :=
  by
    obtain ⟨C,hC,hTrace⟩:=actualU01BareTraceActionBounded432 (n:=r.geometry.n)
    let B:=fun U=>C*Real.exp C*‖actualU01SharpRealVacuumIntegrand432 r η z U‖
    have h:=actualU01SharpBareBetaDerivativeEnvelope432 r η z C hC hTrace
    exact ⟨B,h.1,h.2.1⟩

/-- Each literal β density and its derivative are measurable
from the same original finite sharp count Borel and continuous
trace. The original real sharp weight is integrable. -/
theorem actualU01SharpBareBetaMeasurable432
    (r:ActualU1FiniteRegulator)(η z b:ℝ):
    AEStronglyMeasurable (actualU01SharpBareBetaDensity432 r η z b)
      (linkMeasure r.geometry.n) ∧
    AEStronglyMeasurable (fun U=>actualU01BareTraceAction432 U*
      actualU01SharpBareBetaDensity432 r η z b U) (linkMeasure r.geometry.n):=by
  have htrace:Measurable (actualU01BareTraceAction432 (n:=r.geometry.n)):=
    actualU01BareTraceActionContinuous432.measurable
  have he:Measurable (fun U:r.gaugeConfig=>Real.exp ((b-r.beta)*actualU01BareTraceAction432 U)):=
    Real.continuous_exp.measurable.comp (measurable_const.mul htrace)
  have hF:AEStronglyMeasurable (actualU01SharpBareBetaDensity432 r η z b) (linkMeasure r.geometry.n):=
    he.aestronglyMeasurable.mul (actualU01SharpRealVacuumIntegrable432 r η z).aestronglyMeasurable
  exact ⟨hF,htrace.aestronglyMeasurable.mul hF⟩

end
end XuGap
