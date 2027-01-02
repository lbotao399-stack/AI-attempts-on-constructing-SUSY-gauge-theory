import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Literal selected physical derivative is Borel by fixed
difference-quotients on the genuine differentiable chart. No
differentiating a Borel mask, and no derivative asserted on
the rough outside. The actual DQ germ is the intended client. -/
namespace Step17Source.Occupied.HardTwo
open Set Filter
open scoped Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable
variable {K E:Type*}[MeasurableSpace K]
variable [NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E][BorelSpace E]
variable [MeasurableSMul ℝ E][MeasurableSub₂ E]

theorem actualOldSelectedBorelDerivative432
    (f:K→ℝ→E)(S:Set K)(hS:MeasurableSet S)
    (hf:∀t:ℝ,Measurable (fun k=>f k t))
    (hd:∀k∈S,DifferentiableAt ℝ (f k) 0):
    Measurable (fun k=>if k∈S then deriv (f k) 0 else 0):=by
  classical
  let t:=fun n:ℕ=>(1:ℝ)/((n:ℝ)+1)
  have ht:Tendsto t atTop (𝓝[≠] (0:ℝ)):=by
    apply tendsto_inf.2
    constructor
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · apply tendsto_principal.2
      exact Eventually.of_forall (fun n=>by
        change t n≠0
        have hp:0<t n:=by dsimp [t];positivity
        exact hp.ne')
  let q:=fun n k=>if k∈S then (t n)⁻¹ • (f k (t n)-f k 0) else 0
  have hq:∀n,Measurable (q n):=fun n=>
    ((((hf (t n)).sub (hf 0)).const_smul (t n)⁻¹).piecewise hS measurable_const)
  apply measurable_of_tendsto_metrizable hq
  apply tendsto_pi_nhds.2
  intro k
  by_cases hk:k∈S
  · have hh:HasDerivAt (f k) (deriv (f k) 0) 0:=(hd k hk).hasDerivAt
    have hq:=hh.tendsto_slope_zero.comp ht
    simpa [q,hk,Function.comp_def] using hq
  · simpa [q,hk] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:E)) atTop (𝓝 0))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSelectedBorelDerivative432
