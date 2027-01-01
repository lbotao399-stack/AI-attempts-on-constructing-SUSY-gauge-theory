import ChargeLimit.AsymZoom

/-! The Hessian quadratic form is positive definite, and its full real Gaussian integral is strictly positive. -/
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

lemma quadratic_le (u : Space E) : D.rate P * size u ≤ form A u/2 := by
  apply ge_of_tendsto (zoom_limit P u)
  have he : Tendsto (fun r : ℝ => put (r⁻¹ • u)) atTop (𝓝 1) := by
    simpa only [LocalHaar.put_zero,Function.comp_def] using
      ((LocalHaar.put_cont E).tendsto 0).comp (scaled u)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (scaled u).eventually (closedBall_mem_nhds _ D.pos),
    he.eventually (closedBall_mem_nhds _ D.small)] with r hr hu hx
  exact D.zoom_le P hr hu (mem_closedBall.mp hx)

end Window

def normal (A : Links E → ℝ) (u : Space E) := Real.exp (-(form A u/2))
def gaussianMass (A : Links E → ℝ) := ∫ u, normal A u

lemma form_cont (A : Links E → ℝ) : Continuous (form A) :=
  (((hessian (cost A) 0).continuous).clm_apply continuous_id)

lemma normal_cont (A : Links E → ℝ) : Continuous (normal A) :=
  ((form_cont A).div_const 2).neg.rexp

namespace Phase
variable (P : Phase A)

include P in
lemma gaussian_int : Integrable (normal A) := by
  obtain ⟨D⟩ := window E
  refine (gaussian E (D.rate_pos P)).mono' (normal_cont A).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [normal,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp,neg_mul]
  exact neg_le_neg (D.quadratic_le P u)

include P in
lemma integral_pos : 0 < gaussianMass A :=
  integral_pos_of_integrable_nonneg_nonzero (x:=0) (normal_cont A) P.gaussian_int
    (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

end Phase

end ChargeLimit.Asymptotic
