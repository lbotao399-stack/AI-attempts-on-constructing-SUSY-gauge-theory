import ActualU01SharpCutoffVacuumPositive432
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual U01 fixed raw β reweighting. Only the literal
Wilson trace multiplier changes, not original collar,
massless Pfaffian, or sharp physical failure test. No
division by W or by the marker at zero. Source only. -/
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01
  ActualNativeCollarCompensatedStartup OriginalMeasure
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualU01BareTraceAction432(U:Config n):ℝ:=
  ∑x:Site n,∑μ:Fin 4,∑ν:Fin 4,
    if μ<ν then traceReal (plaquette U x μ ν)/2 else 0

/-- Exact original product-Haar gauge density reweighting,
including all zeros. No cutoff change. -/
theorem actualU01BareGaugeReweight432(β β0:ℝ)(U:Config n):
    gaugeDensity β U=
      Real.exp ((β-β0)*actualU01BareTraceAction432 U)*gaugeDensity β0 U:=by
  have hslot(x:Site n)(μ ν:Fin 4):
    (if μ<ν then plaquetteWeight β (plaquette U x μ ν) else 1)=
      Real.exp ((β-β0)*(if μ<ν then traceReal (plaquette U x μ ν)/2 else 0))*
      (if μ<ν then plaquetteWeight β0 (plaquette U x μ ν) else 1):=by
    by_cases h:μ<ν
    · simp only [h,if_true,plaquetteWeight,←mul_assoc,←Real.exp_add]
      congr 2
      ring
    · simp [h]
  unfold gaugeDensity actualU01BareTraceAction432
  simp_rw [hslot,Finset.prod_mul_distrib,←Real.exp_sum,Finset.mul_sum]

/-- Exact same original frozen β0 physical vacuum and actual
sharp scalar marker, reweighted in β only.
The definition extends to arbitrary real β and preserves
the exact original density at every actual admissible β. -/
def actualU01SharpBareBetaDensity432
    (r:ActualU1FiniteRegulator)(η z β:ℝ)(U:r.gaugeConfig):ℝ:=
  Real.exp ((β-r.beta)*actualU01BareTraceAction432 U)*
    actualU01SharpRealVacuumIntegrand432 r η z U

theorem actualU01SharpBareBetaDensityLiteral432
    (r:ActualU1FiniteRegulator)(η z β:ℝ)(hβ:0≤β)(U:r.gaugeConfig):
    actualU01SharpBareBetaDensity432 r η z β U=
      actualU01SharpRealVacuumIntegrand432 {r with beta:=β,beta_nonneg:=hβ} η z U:=by
  unfold actualU01SharpBareBetaDensity432 actualU01SharpRealVacuumIntegrand432
    OriginalMeasure.weight
  rw [actualU01BareGaugeReweight432 β r.beta U]
  ring

/-- Exact pointwise derivative all ranks including original
gauge zeros and zero sharp multiplier. No normalized
configuration-level inverse anywhere. -/
theorem actualU01SharpBareBetaDensityDerivative432
    (r:ActualU1FiniteRegulator)(η z β:ℝ)(U:r.gaugeConfig):
    HasDerivAt (fun b=>actualU01SharpBareBetaDensity432 r η z b U)
      (actualU01BareTraceAction432 U*actualU01SharpBareBetaDensity432 r η z β U) β:=by
  have hlin:HasDerivAt (fun b:ℝ=>(b-r.beta)*actualU01BareTraceAction432 U)
      (actualU01BareTraceAction432 U) β:=by
    simpa using ((hasDerivAt_id β).sub_const r.beta).mul_const
      (actualU01BareTraceAction432 U)
  have he:HasDerivAt
      (fun b:ℝ=>Real.exp ((b-r.beta)*actualU01BareTraceAction432 U))
      (Real.exp ((β-r.beta)*actualU01BareTraceAction432 U)*actualU01BareTraceAction432 U) β:=
    hlin.exp
  simpa [actualU01SharpBareBetaDensity432,mul_assoc,mul_comm,mul_left_comm] using
    he.mul_const (actualU01SharpRealVacuumIntegrand432 r η z U)

end
end XuGap
