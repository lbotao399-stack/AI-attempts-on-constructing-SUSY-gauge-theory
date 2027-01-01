import ChargeLimit.AsymBowl

/-! Bound the rescaled density on the full real tangent space, including the moving boundary of its support. -/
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

def rescaled (A q : Links E → ℝ) (r : ℝ) (u : Space E) :=
  D.amp q (r⁻¹ • u) * Real.exp (-zoom A r u)

include P in
lemma rescaled_measurable (hq : Continuous q) (r : ℝ) : Measurable (D.rescaled A q r) := by
  have hu : Continuous (fun u : Space E => r⁻¹ • u) := by fun_prop
  have hx : Continuous (zoom A r) :=
    continuous_const.mul ((P.cont.sub continuous_const).comp ((LocalHaar.put_cont E).comp hu))
  exact ((D.amp_measurable hq).comp hu.measurable).mul hx.neg.rexp.measurable

lemma dominates (hm : 0 ≤ M) (h : ∀ u, |D.amp q u| ≤ M) (hr : 0 < r) (u : Space E) :
    ‖D.rescaled A q r u‖ ≤ M * Real.exp (-D.rate P * size u) := by
  by_cases he : D.amp q (r⁻¹ • u) = 0
  · rw [rescaled,he,zero_mul,norm_zero]
    positivity
  obtain ⟨hu,hv⟩ := D.near he
  rw [rescaled,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),neg_mul]
  exact mul_le_mul (h _) (Real.exp_le_exp.mpr (neg_le_neg (D.zoom_le P hr hu hv)))
    (Real.exp_pos _).le hm

include P in
lemma rescaled_limit (hq : Continuous q) (u : Space E) :
    Tendsto (fun r => D.rescaled A q r u) atTop (𝓝 (D.w 0 * q 1 * normal A u)) :=
  ((D.amp_limit hq).comp (scaled u)).mul (zoom_limit P u).neg.rexp

end Window

end ChargeLimit.Asymptotic
