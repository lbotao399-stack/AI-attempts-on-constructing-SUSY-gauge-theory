import ChargeLimit.PanelProduct
import ChargeLimit.PanelJacobi

/-! Dimension-free upper bound on the third logarithmic derivative. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.TraceBound

open Matrix
variable {J : Type} [Fintype J] {A B C : Matrix J J ℝ} {M : ℝ}

variable {D : Matrix J J ℝ} {r : ℝ}

lemma cubic (hc : rows C M) (hk : cols C M) (hm : 0 ≤ M)
    (ha : rows A r) (hl : cols A r) (hr : 0 ≤ r) (B D : Matrix J J ℝ) :
    |third C A B D| ≤ M * total D + 3 * (M*r*M * total B) +
      2 * (M*r * (M^2 * size A)) := by
  have hu := prod_rows hc ha hr
  have hv := prod_cols hk hl hm
  have hg := mul_nonneg hm hr
  have h1 := trace_one hc D
  have h2 := trace_one (prod_rows hu hc hm) B
  have h3 := (cube hu hv hg).trans (mul_le_mul_of_nonneg_left (size_le hc hk hm A) hg)
  unfold third
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left h3 (by norm_num)

end ChargeLimit.TraceBound
