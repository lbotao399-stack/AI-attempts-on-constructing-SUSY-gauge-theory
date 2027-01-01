import ChargeLimit.StationLocal

/-! Upper quadratic growth in unrestricted directions controls a universal trial state, uniformly in the inverse coupling. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma growth (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) :
    action c s X - action c s (0:Field N) ≤ L.C * sq X := by
  obtain ⟨t,ht,h⟩ := L.mean_action hs hx L.origin
  rw [sub_zero] at h
  have hh := between hx L.origin (Ioo_subset_Icc_self ht)
  rw [sub_zero] at hh
  obtain ⟨W,hw,he⟩ := L.mean hs hh L.origin X
  rw [L.stationary hs,sub_zero,sub_zero,line,zero_add,map_smul,smul_apply,smul_eq_mul] at he
  rw [h,line,zero_add,he]
  have hu := L.upper hs hw X X
  have hq := mul_le_mul_of_nonneg_left (le_abs_self (hessian (action c s) W X X)) ht.1.le
  have hd := mul_le_of_le_one_left (abs_nonneg (hessian (action c s) W X X)) ht.2.le
  linarith

theorem classical_upper (hx : ‖X‖ ≤ L.radius) :
    Tree.wilson (field X) ≤ L.C * sq X := by
  have h := L.growth L.zero_le hx
  rwa [zero_action,sub_zero,classical] at h

theorem rate_upper (hb : 0 < β) (hs : |4/β| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) :
    Tree.rate β c (field X) ≤ L.C * sq X := by
  have h := L.growth hs hx
  rw [(L.weight hb hs hx).2,(L.weight hb hs L.origin).2,field_zero] at h
  unfold Tree.rate
  linarith

end Bounds

end ChargeLimit.Chart
