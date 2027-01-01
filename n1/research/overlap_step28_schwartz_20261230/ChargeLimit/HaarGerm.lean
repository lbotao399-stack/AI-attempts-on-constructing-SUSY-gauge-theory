import ChargeLimit.HaarJacobian

/-! Differentiate the shifted inverse chart exactly at any center, including large angles. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

lemma chart_diff (u : Vec) : DifferentiableAt ℝ (offset (link u)) u := by
  have hv : ContDiff ℝ 2 (fun w => ((link u)⁻¹).val * (link w).val) :=
    contDiff_const.mul Chart.link_smooth
  have he : ((link u)⁻¹).val * (link u).val = 1 :=
    congrArg (fun g : SU2 => g.val) (inv_mul_cancel (link u))
  have hd : DifferentiableAt ℝ ambient (((link u)⁻¹).val * (link u).val) := by
    rw [he]
    exact Chart.Coordinates.ambient_smooth.differentiableAt (by simp)
  exact hd.comp (f:=fun w => ((link u)⁻¹).val * (link w).val) u (hv.differentiable (by norm_num) u)

lemma tangent_read (u : Vec) :
    fderiv ℝ ambient 1 (Tree.gen u) = u := by
  have hd : HasFDerivAt ambient (fderiv ℝ ambient 1) (Tree.chart u 0).val := by
    rw [(Tree.realize u).initial]
    exact (Chart.Coordinates.ambient_smooth.differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 (Tree.realize u).matrix
  have he : (fun t : ℝ => ambient (Tree.chart u t).val) =ᶠ[𝓝 0] fun t => t • u := by
    have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • u) by fun_prop).tendsto 0
    filter_upwards [ht.eventually Chart.Coordinates.read_link] with t hu
    rw [Chart.scaled] at hu
    exact hu
  have ht : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
  exact h.unique (ht.congr_of_eventuallyEq he)

end ChargeLimit.LocalHaar
