import ChargeLimit.AsymDilation

/-! Dominated convergence for the near part, with the exact continuous Haar amplitude retained. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

namespace Window
variable (D : Window E) (P : Phase A)

include P in
theorem interior (hq : Continuous q) :
    Tendsto (fun r : ℝ => r^dim E * ∫ x, D.localPart A q r x ∂law E)
      atTop (𝓝 (D.w 0 * q 1 * gaussianMass A)) := by
  obtain ⟨M,hm,h⟩ := D.amp_bound hq
  have hd := tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (F:=D.rescaled A q) (f:=fun u => D.w 0 * q 1 * normal A u)
    (fun u => M * Real.exp (-D.rate P * size u))
    (Eventually.of_forall fun r => (D.rescaled_measurable P hq r).aestronglyMeasurable)
    ((eventually_gt_atTop (0:ℝ)).mono fun r hr => Eventually.of_forall (D.dominates P hm h hr))
    ((gaussian E (D.rate_pos P)).const_mul M)
    (Eventually.of_forall (D.rescaled_limit P hq))
  rw [integral_const_mul] at hd
  exact hd.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ => D.dilation P.cont hq)

end Window

end ChargeLimit.Asymptotic
