import ChargeLimit.CubicMass

/-! Compare the true stationary value to the quadratic Schur energy in both directions. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

namespace Modulus
variable {L : Bounds c} (P : Modulus L) {A : Tree.Links N}

lemma opt_small (L : Bounds c) (A : Tree.Links N) :
    ‖encode (Forest.optimum N A)‖ ≤ (1+L.K) * ‖A‖ := by
  rw [← L.identify]
  exact (L.response_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (seed_le A) (add_nonneg zero_le_one L.K_pos.le))

def error := 6*P.K * budget L

lemma error_pos : 0 < P.error := mul_pos (mul_pos (by norm_num) P.large) budget_pos

lemma pinch (hr : r ≤ P.width) (hs : |s| ≤ r) (ha : ‖A‖ ≤ L.margin)
    (hh : (1+L.K) * ‖A‖ ≤ r) :
    |L.reduced s A - action c s (0:Field N) - Tree.effective A / 4| ≤
      P.error * r * Forest.mass A := by
  have hu := hs.trans (P.within hr)
  have hx := (L.lift_small hu ha).trans hh
  have hy := (opt_small L A).trans hh
  have h := hr.trans (min_le_left _ _)
  have hp : 0 ≤ 6*P.K*r := mul_nonneg (mul_pos (by norm_num) P.large).le ((abs_nonneg s).trans hs)
  have h1 := (P.expand h hs hx).trans (mul_le_mul_of_nonneg_left (P.size hr hs ha hx) hp)
  have h2 := (P.expand h hs hy).trans (mul_le_mul_of_nonneg_left (opt_bound L A) hp)
  rw [links_encode,Forest.optimum_energy] at h2
  have hl := Tree.least (L.fiber hu ha).down
  have ht := L.least hu ha (hy.trans (P.within hr)) (optimum_mem A)
  rw [reduced,error,abs_le]
  constructor
  · linarith only [(abs_le.mp h1).1,hl]
  · linarith only [(abs_le.mp h2).2,ht,nonneg (encode (Forest.optimum N A) - L.lift s A)]

end Modulus

end Bounds

end ChargeLimit.Chart
