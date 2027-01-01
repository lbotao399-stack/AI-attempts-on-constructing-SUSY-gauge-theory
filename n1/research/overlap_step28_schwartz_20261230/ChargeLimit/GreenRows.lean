import ChargeLimit.GreenOperator
import ChargeLimit.GreenProject

/-! Square norm, row bound and coercivity for the derivative of the projected gradient. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

theorem block_sq (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    sq (block c s X Y) ≤ L.C^2 * sq Y := by
  apply L.dual hs hx
  rw [← inner_self]
  exact block_eval _ _ (block_free _ _)

theorem block_norm (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    ‖block c s X Y‖ ≤ count 1 * L.C * ‖Y‖ := by
  have h (A B : Field N) : sq (block c s X A - block c s X B) ≤ L.C^2 * sq (A-B) := by
    rw [← map_sub]
    exact L.block_sq hs hx _
  have he : ‖block c s X Y - block c s X 0‖ ≤ count 1 * L.C * ‖Y-(0:Field N)‖ := by
    refine (pi_norm_le_iff_of_nonneg
      (mul_nonneg (mul_nonneg (count_pos _).le L.C_pos.le) (norm_nonneg _))).mpr fun i => ?_
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact localized (f:=block c s X) L.C_pos.le i 1 Y 0 (h _ _)
      (block_small (L.ready hs hx) (fun _ k => splice_eq k Y 0))
  simpa only [map_zero,sub_zero] using he

lemma block_lower (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : Free Y) :
    sq Y ≤ 128 * inner (block c s X Y) Y := by
  rw [block_eval _ _ hy]
  exact L.lower hs hx hy

theorem block_injective (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius)
    (hy : Free Y) (hz : Free Z) (he : block c s X Y = block c s X Z) : Y = Z := by
  by_contra h
  have hh := L.block_lower hs hx (hy.sub hz)
  rw [map_sub,he,sub_self] at hh
  simp only [inner,Pi.zero_apply,zero_mul,Finset.sum_const_zero,mul_zero] at hh
  exact (sq_pos h).not_ge hh

end Bounds

end ChargeLimit.Chart
