import ChargeLimit.ChartHessian
import ChargeLimit.ChartBounds

/-! At the unit field the first variation vanishes for the full weighted action as well as the classical one. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma ready (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) : Ready c s X :=
  fun p _ => (L.good _ (window_le p hs hx)).2.1

lemma positive (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (p : Face N) :
    0 < c (Force.loop p (field X)) :=
  (L.good _ (window_le p hs hx)).1

@[simp] lemma zero_le : |(0:ℝ)| ≤ L.radius := by simpa using L.pos.le
@[simp] lemma origin : ‖(0:Field N)‖ ≤ L.radius := by simpa using L.pos.le

lemma flat_atom (hc : IsCutoff c) (s : ℝ) (v : Box) :
    HasDerivAt (fun t : ℝ => atom c (s,t • v)) 0 0 := by
  obtain ⟨K⟩ := Force.collar hc
  have hd := (trace_smooth.comp (show ContDiff ℝ 2 (fun t : ℝ => t • v) by fun_prop)).differentiable
    (by norm_num) 0
  have hm : IsLocalMax (fun t : ℝ => trace (t • v)) 0 := by
    apply Eventually.of_forall
    intro t
    change trace (t • v) ≤ trace ((0:ℝ) • v)
    rw [zero_smul,trace,trace,loop_zero,show Force.tr 1 = 2 by norm_num [Force.tr,Matrix.trace_one]]
    exact (abs_le.mp (Force.tr_bound _)).2
  have ht : HasDerivAt (fun t : ℝ => trace (t • v)) 0 0 :=
    hd.hasDerivAt.congr_deriv (hm.hasDerivAt_eq_zero hd.hasDerivAt)
  have hp : K.k (trace ((0:ℝ) • v)) ≠ 0 := by
    rw [zero_smul,trace,loop_zero,← K.eq]
    exact hc.one.ne'
  have hk := ((K.smooth.differentiable (by simp) _).hasDerivAt.comp 0 ht).log hp
  have he := (((ht.div_const 2).const_sub 1).const_mul 4).sub (hk.const_mul s)
  simpa only [atom,K.eq,Function.comp_apply,trace,mul_zero,zero_div,neg_zero,sub_zero,Pi.sub_def] using he

theorem stationary (hs : |s| ≤ L.radius) (Y : Field N) :
    fderiv ℝ (action c s) 0 Y = 0 := by
  have ha := L.ready hs (N:=N) L.origin
  have hd := first (f:=action c s) (x:=0) (u:=Y) (t:=0) (by rw [start]; exact ha.smooth)
  rw [start] at hd
  apply hd.unique
  have h := HasDerivAt.fun_sum (u:=faces N)
    (A:=fun p t => atom c (s,t • read p Y)) (A':=fun _ => 0)
    (fun p _ => flat_atom L.valid s (read p Y))
  rw [Finset.sum_const_zero] at h
  simp only [line,zero_add]
  exact h

end Bounds

end ChargeLimit.Chart
