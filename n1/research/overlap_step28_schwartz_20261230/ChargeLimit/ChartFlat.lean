import ChargeLimit.ChartCold

/-! Identification of the flat Hessian by uniqueness of the quadratic limit of the actual Wilson weight. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma zero_action (c : SU2 → ℝ) (N : ℕ+) : action c 0 (0:Field N) = 0 := by
  have ha : trace 0 = 2 := by rw [trace,loop_zero]; norm_num [Force.tr,Matrix.trace_one]
  have h (p : Face N) : window p 0 0 = 0 := rfl
  simp only [action,h,atom,Prod.fst_zero,Prod.snd_zero,ha]
  norm_num

theorem flat (hc : IsCutoff c) (Y : Field N) :
    diag (action c 0) 0 Y = Tree.kinetic (links Y) / 2 := by
  obtain ⟨K⟩ := bounds hc
  have ha : ContDiffAt ℝ 2 (action c 0) (0:Field N) := (K.ready K.zero_le K.origin).smooth
  have hd := Chart.first (x:=0) (u:=Y) (t:=0) (f:=action c 0) (by rwa [start])
  rw [start,K.stationary K.zero_le] at hd
  have hv := Thermal.Vacuum.quadratic
    (f:=fun t => action c 0 (line 0 Y t))
    ((show ContDiffAt ℝ 2 (action c 0) (line 0 Y 0) by rwa [start]).comp 0
      (smooth_line (0:Field N) Y).contDiffAt) hd
  rw [along ha,start,zero_action] at hv
  simp only [line,zero_add,sub_zero,classical,field_smul] at hv
  have hh := tendsto_nhds_unique hv (Tree.lifted (links Y)).cost
  linarith

lemma drift (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    |diag (action c s) X Y - diag (action c 0) 0 Y| ≤ (6/1024) * sq Y := by
  rw [diag,diag,(L.ready hs hx).second,(L.ready L.zero_le L.origin).second,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ faces N, 1/1024 * ‖here p Y‖^2 := by
      apply Finset.sum_le_sum
      intro p _
      rw [pow_two,← mul_assoc]
      exact L.error (window_le p hs hx) _ _
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith [incidence Y]

end Bounds

end ChargeLimit.Chart
