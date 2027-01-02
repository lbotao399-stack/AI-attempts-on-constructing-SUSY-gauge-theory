import HeatRatio
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! Continuity on the closed regular set suffices for every heat tilt.
No measurability assumption on the integrands after tilting is needed. -/
namespace Paper.Reflection
open MeasureTheory Matrix YM.CF YM.CF.Lat
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+}

def traceRatio (cut : Lattice N) (u : ℝ) (k : ℕ) (U : GaugeField (N*2)) : ℝ :=
  let A := hermitianWilson cut (fermionLinks U)
  Real.exp ((Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
      (u / 4 * (Matrix.trace (localTraceMatrix A k)).re - 6 * (N.val:ℝ)^4 * Real.log 2))

theorem trace_ratio_continuous (cut : Lattice N) (u : ℝ) (k : ℕ) :
    ContinuousOn (traceRatio cut u k) {U | Regular (fermionLinks U)} := by
  let A := fun U : GaugeField (N*2) => hermitianWilson cut (fermionLinks U)
  let f := fun x : ℝ => Real.log (Real.cosh (u*x/2))
  let s := {U : GaugeField (N*2) | Regular (fermionLinks U)}
  have ha : Continuous A := (hermitian_continuous cut).comp links_continuous
  have hf : Continuous f :=
    (Real.continuous_cosh.comp ((continuous_const.mul continuous_id').div_const 2)).log
      (fun _ => (Real.cosh_pos _).ne')
  have hs (U) (h : U ∈ s) : Safe (A U) := by
    have q := band adjointHom (fermionLinks U) cut (plaq_regular _ h)
    rw [hermitian_is] at q
    exact q
  have hc : ContinuousOn (fun U => cfc f (A U)) s := by
    refine ContinuousOn.cfc' (isCompact_closedBall (0:ℝ) 16) f ha.continuousOn ?_ ?_ hf.continuousOn
    · intro U h x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (spectrum.norm_le_norm_of_mem hx).trans (hs U h).bound
    · exact fun U h => (hs U h).self
  have ht : Continuous (fun B : FieldOp N => (Matrix.trace B).re) :=
    Complex.continuous_re.comp (Continuous.matrix_trace continuous_id')
  have hb : Continuous fun U => rsApprox (A U) k :=
    continuous_finsetSum _ fun i _ => (continuous_rsTerm i).comp ha
  have hp : Continuous fun U => approxP (A U) k :=
    (continuous_const (y := (1/2:ℝ))).smul ((continuous_const (y := (1:FieldOp N))).add (((continuous_const (y := (1/16:ℝ))).smul ha).mul hb))
  have hl : Continuous fun U => localTraceMatrix (A U) k :=
    ha.mul (((continuous_const (y := (2:ℝ))).smul hp).sub (continuous_const (y := (1:FieldOp N))))
  exact (((ht.comp_continuousOn hc).div_const 2).sub
    ((continuous_const.mul (ht.comp hl)).sub continuous_const).continuousOn).rexp

theorem trace_ratio_measurable (cut : Lattice N) (u : ℝ) (k : ℕ)
    {μ : Measure (GaugeField (N*2))} (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) :
    AEStronglyMeasurable (traceRatio cut u k) μ := by
  have hm : MeasurableSet {U : GaugeField (N*2) | Regular (fermionLinks U)} :=
    (regular_closed.preimage links_continuous).measurableSet
  have he : μ.restrict {U | Regular (fermionLinks U)} = μ :=
    Measure.restrict_eq_self_of_ae_mem h
  exact he ▸ (trace_ratio_continuous cut u k).aestronglyMeasurable (μ := μ) hm

end
end Paper.Reflection
