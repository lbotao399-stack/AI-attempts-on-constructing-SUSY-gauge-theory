import ChargeLimit.DampSolve

/-! For small boundary data the cutoff of the iteration is inactive and the genuine Euler equation holds. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {V W : Field N}

def margin := L.radius / (4*(1+L.K))
def actual (s : ℝ) (V : Field N) := V + L.solve s V

lemma margin_pos : 0 < L.margin := by
  have := L.K_pos
  have := L.pos
  unfold margin
  positivity

lemma margin_le : L.margin ≤ L.radius/4 := by
  have h := L.K_pos
  rw [margin,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_nonneg L.pos.le h.le]

lemma room (hv : ‖V‖ ≤ L.margin) : ‖V‖ ≤ L.radius/2 := by linarith [L.margin_le,L.pos]

lemma interior (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.margin) :
    ‖V‖ + ‖L.solve s V‖ ≤ L.radius/4 := by
  have h := L.K_pos
  have he := L.small hs (L.room hv)
  rw [margin,le_div_iff₀ (by positivity)] at hv
  linarith

lemma actual_le (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.margin) :
    ‖L.actual s V‖ ≤ L.radius := by
  exact (norm_add_le _ _).trans ((L.interior hs hv).trans (by linarith [L.pos]))

lemma actual_small (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.margin) :
    ‖L.actual s V‖ ≤ (1+L.K) * ‖V‖ :=
  (norm_add_le _ _).trans (by rw [add_mul,one_mul]; exact add_le_add le_rfl (L.small hs (L.room hv)))

theorem euler (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.margin) :
    grad c s (L.actual s V) = 0 := by
  have hr := L.room hv
  have he := L.fixed hs hr
  have ht : ‖L.solve s V‖ ≤ L.radius/2 := by
    linarith [L.interior hs hv,L.pos,norm_nonneg V]
  rw [advance,clip_eq (L.solve_free hs hr) ht,update,sub_eq_self] at he
  exact (smul_eq_zero.mp he).resolve_left L.step_pos.ne'

lemma actual_stable (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.margin) (hw : ‖W‖ ≤ L.margin) :
    ‖L.actual s V - L.actual s W‖ ≤ (1+L.K) * ‖V-W‖ := by
  rw [actual,actual,add_sub_add_comm,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (L.stable hs (L.room hv) (L.room hw)))

end Bounds

end ChargeLimit.Chart
