import ChargeLimit.ChartCold

/-! The chart action is the actual negative logarithm of the cutoff Wilson weight up to the field-independent constant. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

theorem weight (hb : 0 < β) (hs : |4/β| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) :
    0 < wilsonWeight β c (field X) ∧
    action c (4/β) X = 4 * (faces N).card - (4/β) * Real.log (wilsonWeight β c (field X)) := by
  have hp (p : Face N) (_ : p ∈ faces N) := L.positive hs hx p
  rw [Laplace.weight_eq β L.valid]
  have he := Finset.prod_pos hp
  refine ⟨mul_pos (Real.exp_pos _) he,?_⟩
  rw [Real.log_mul (Real.exp_pos _).ne' he.ne',Real.log_exp,
    Real.log_prod (fun p h => (hp p h).ne')]
  simp only [action,atom,trace,window,loop_eq,Finset.sum_sub_distrib,← Finset.mul_sum]
  unfold Force.action Force.energy
  rw [Finset.sum_sub_distrib]
  field_simp
  ring

end Bounds

end ChargeLimit.Chart
