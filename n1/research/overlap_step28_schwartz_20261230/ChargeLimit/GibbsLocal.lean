import ChargeLimit.CoordinateTheorem

/-! Second-order upper estimate around any stationary background in the same box. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

theorem upper_gap (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius)
    (hf : Free (X-Y)) (hg : grad c s Y = 0) :
    action c s X - action c s Y ≤ L.C * sq (X-Y) := by
  obtain ⟨t,ht,h⟩ := L.mean_action hs hx hy
  obtain ⟨W,hw,he⟩ := L.mean hs (between hx hy (Ioo_subset_Icc_self ht)) hy (X-Y)
  rw [grad_eq_zero.mp hg _ hf,sub_zero,show line Y (X-Y) t - Y = t • (X-Y) by simp [line],
    map_smul,smul_apply,smul_eq_mul] at he
  rw [h,he]
  have hu := L.upper hs hw (X-Y) (X-Y)
  have hq := mul_le_mul_of_nonneg_left
    (le_abs_self (hessian (action c s) W (X-Y) (X-Y))) ht.1.le
  have hd := mul_le_of_le_one_left
    (abs_nonneg (hessian (action c s) W (X-Y) (X-Y))) ht.2.le
  linarith

end Bounds
namespace Coordinates
open Force (chord)

theorem locally : ∃ b J : ℝ, 0 < b ∧ 0 < J ∧ ∀ g h : SU2,
    chord g < b → chord h < b → ‖log g - log h‖ ≤ J * ‖g.val-h.val‖ := by
  obtain ⟨K,S,hS,h⟩ := (ambient_smooth.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith
  obtain ⟨b,hb,he⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨b,max 1 (K:ℝ),hb,one_pos.trans_le (le_max_left _ _),fun g k hg hk => ?_⟩
  have hm (g : SU2) (hg : chord g < b) : g.val ∈ S := by
    apply he
    rw [mem_ball,dist_eq_norm]
    exact hg
  have hh := h.dist_le_mul _ (hm g hg) _ (hm k hk)
  rw [dist_eq_norm,dist_eq_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Coordinates

end ChargeLimit.Chart
