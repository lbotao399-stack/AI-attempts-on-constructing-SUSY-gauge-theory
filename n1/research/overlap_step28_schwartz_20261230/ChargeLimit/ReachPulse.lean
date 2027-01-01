import ChargeLimit.ReachSeed
import ChargeLimit.ReachPoint

/-! Uniform exponential decay of the Schur optimizing lifts of arbitrary coarse basis vectors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}

lemma component_le {f : Chart.Field N →L[ℝ] Chart.Field N} (hK : 0 ≤ K)
    (h : ∀ u, ‖f u‖ ≤ K * ‖u‖) (x y : Index N) : |f (unit y) x| ≤ K := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ((h _).trans
    (mul_le_of_le_one_right hK (Chart.unit_norm y)))

lemma lift_decay (L : Bounds c) (hD : 0 < D) (h : ∀ n, L.gain n ≤ D * L.decay^n)
    (a : Coarse N) :
    Damped L.decay (front L.decay (1+L.K) (D*L.K)) (cross N a) (lift a) := by
  have hk := L.K_pos
  intro y
  rw [lift_eq L,comm]
  apply point L.decay_pos L.decay_lt (by positivity) (by positivity)
    (component_le (by positivity) (L.response_bound _ _) _ _)
  intro n hn
  have he := L.exterior L.zero_le L.origin (pulse_vanish hn)
  refine he.trans ((mul_le_of_le_one_right (mul_nonneg (L.gain_pos _).le hk.le)
    (Chart.unit_norm _)).trans ?_)
  rw [mul_right_comm D L.K]
  exact mul_le_mul_of_nonneg_right (h n) hk.le

lemma green_decay (L : Bounds c) (hD : 0 < D) (h : ∀ n, L.gain n ≤ D * L.decay^n)
    (x y : Index N) :
    |FreeHessian.kernel L N (unit y) x| ≤
      front L.decay L.total (D*L.total) * L.decay ^ steps x y := by
  have ht := L.total_pos
  apply point L.decay_pos L.decay_lt ht.le (by positivity)
    (component_le ht.le (L.bound _ _) _ _)
  intro n hn
  have hs : ¬ Near n x y := fun hh => hn (hh.mono (Nat.le_succ _))
  have he := L.outside L.zero_le L.origin (pulse_vanish hs)
  refine he.trans ((mul_le_of_le_one_right (mul_nonneg (L.gain_pos _).le ht.le)
    (Chart.unit_norm _)).trans ?_)
  rw [mul_right_comm D L.total]
  exact mul_le_mul_of_nonneg_right (h n) ht.le

end ChargeLimit.LocalResponse
