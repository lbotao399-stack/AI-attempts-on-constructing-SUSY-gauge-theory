import ChargeLimit.AsymAmp

/-! Dilation by the inverse square root of the coupling and the directional quadratic limit. -/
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

def zoom (A : Links E → ℝ) (r : ℝ) (u : Space E) :=
  r^2 * increment A (put (r⁻¹ • u))

omit [Fintype E] in
lemma scaled (u : Space E) : Tendsto (fun r : ℝ => r⁻¹ • u) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul_const u

include P in
lemma zoom_limit (u : Space E) : Tendsto (fun r => zoom A r u) atTop (𝓝 (form A u/2)) := by
  have ht : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact inv_ne_zero hr.ne'
  refine ((P.quadratic u).comp ht).congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply,zoom,inv_pow,div_inv_eq_mul,mul_comm]

def rate := (D.J * P.K)⁻¹

lemma rate_pos : 0 < D.rate P := inv_pos.mpr (mul_pos D.large P.pos)

lemma lower (hu : u ∈ D.U) (hx : dist (put u) 1 ≤ D.d) :
    D.rate P * size u ≤ increment A (put u) := by
  rw [rate,inv_mul_le_iff₀ (mul_pos D.large P.pos),mul_assoc]
  exact (D.bound u hu hx).trans (mul_le_mul_of_nonneg_left (P.gap _) D.large.le)

lemma zoom_le (hr : 0 < r) (hu : r⁻¹ • u ∈ D.U) (hx : dist (put (r⁻¹ • u)) 1 ≤ D.d) :
    D.rate P * size u ≤ zoom A r u := by
  have he := mul_le_mul_of_nonneg_left (D.lower P hu hx) (sq_nonneg r)
  rw [scaling,inv_pow,mul_left_comm (r^2),mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne')] at he
  exact he

end Window

end ChargeLimit.Asymptotic
