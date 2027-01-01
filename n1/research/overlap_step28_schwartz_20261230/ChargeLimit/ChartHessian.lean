import ChargeLimit.ChartAction

/-! The full chart Hessian evaluated on arbitrary directions is the sum of the actual square Hessians. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {X : Field N}

theorem Ready.second (h : Ready c s X) (Y Z : Field N) :
    hessian (action c s) X Y Z =
      ∑ p ∈ faces N, hessian (atom c) (window p s X) (here p Y) (here p Z) := by
  have h1 := Chart.second (f:=action c s) (u:=Y) (x:=X) (t:=0)
    (by rw [start]; exact h.smooth) Z
  rw [start] at h1
  have ht : Tendsto (line X Y) (𝓝 0) (𝓝 X) := by
    simpa only [start] using (smooth_line X Y).continuous.tendsto 0
  have h2 : HasDerivAt
      (fun t => ∑ p ∈ faces N, fderiv ℝ (atom c) (window p s (line X Y t)) (here p Z))
      (∑ p ∈ faces N, hessian (atom c) (window p s X) (here p Y) (here p Z)) 0 := by
    apply HasDerivAt.fun_sum
    intro p hp
    have he := Chart.second (f:=atom c) (u:=here p Y) (x:=window p s X) (t:=0)
      (by rw [start]; exact h p hp) (here p Z)
    rw [start] at he
    simpa only [affine] using he
  exact h1.unique (h2.congr_of_eventuallyEq
    ((ht.eventually h.eventually).mono fun _ ha => ha.first Z))

lemma derivative_zero (h : Ready c s X)
    (hmin : IsLocalMin (action c s) X) (Y : Field N) : fderiv ℝ (action c s) X Y = 0 := by
  have he := (hmin.hasFDerivAt_eq_zero (h.smooth.differentiableAt (by norm_num)).hasFDerivAt)
  rw [he]
  rfl

end ChargeLimit.Chart
