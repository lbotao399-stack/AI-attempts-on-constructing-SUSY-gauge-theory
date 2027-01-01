import ChargeLimit.ProbeScales

/-! The auxiliary integrand agrees pointwise with the physical integrand at every centred background. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}


def raw (H : Force.Collar c) (β : ℝ) (Y : Links (Free N)) (X : Chart.Field N) :=
  cutoff H Y X * Real.exp (-β * phase Y X)

lemma raw_nn (H : Force.Collar c) (β : ℝ) (Y : Links (Free N)) (X : Chart.Field N) :
    0 ≤ raw H β Y X :=
  mul_nonneg (cutoff_nn _ _ _) (Real.exp_pos _).le

lemma raw_zero (H : Force.Collar c) (β : ℝ) (Y : Links (Free N)) :
    raw H β Y 0 = integrand β c 1 Y := by
  rw [raw,actual_cut,phase_zero,Chart.field_zero,one_mul]
  rfl

lemma raw_at (hx : field X = fill V (Fluctuation.center V))
    (H : Force.Collar c) (β : ℝ) (Y : Links (Free N)) :
    raw H β Y X = Real.exp (β * (Optimum.minimum V / 4)) *
      integrand β c V (Fluctuation.center V * Y) := by
  rw [raw,phase_eq (centered hx),FreeHessian.shift_eq hx,Fluctuation.origin,
    actual_cut,hx,FreeHessian.full_field,integrand,prefactor,Fluctuation.energy,
    mul_left_comm (Real.exp _),← Real.exp_add]
  congr 2
  ring

def factor : ℝ := 6 * Real.exp 2
def price (R β : ℝ) (c : SU2 → ℝ) (Y : Links (Free N)) :=
  factor * (integrand β c 1 Y + major R β Y)

lemma factor_pos : 0 < factor := by unfold factor; positivity

lemma price_int (R β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    Integrable (price R β c) (law (Free N)) :=
  ((int_ok β hc 1).add (major_int R β N)).const_mul _

lemma price_bound (R β : ℝ) (hc : IsCutoff c) (N : ℕ+)
    (h : (∫ Y, major R β Y ∂law (Free N)) ≤ partition β c (1:GaugeField N)) :
    (∫ Y, price R β c Y ∂law (Free N)) ≤
      (2*factor)*partition β c (1:GaugeField N) := by
  rw [show 2 * factor = factor * 2 by ring,mul_assoc, two_mul]
  unfold price
  rw [integral_const_mul,integral_add (int_ok β hc _) (major_int R β N)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) factor_pos.le

end ChargeLimit.Laplace.Probe
