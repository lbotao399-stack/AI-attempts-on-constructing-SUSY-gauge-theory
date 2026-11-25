-- SPDX-License-Identifier: Apache-2.0
import OctoberAbsoluteDeterminant
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.RG YM.PhysicalNext.Repeat.Legato Asymptotics Filter Finset
open scoped Topology BigOperators

private theorem count_over_scale {G : Gauge} (R : Run G) :
    Tendsto (fun n : ℕ => (n:ℝ) / R.family.S.scale n) atTop (𝓝 0) := by
  let S := R.family.S
  let f (s : ℕ) := Real.log (S.block s).val
  have logpos (s : ℕ) : 0 < f s := Real.log_pos (by exact_mod_cast
    (show 1 < (S.block s).val from lt_of_lt_of_le (by decide) (S.block_large s)))
  have logs (n : ℕ) : ∑ s ∈ range n, f s = S.scale n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,Schedule.scale_succ]
  have grows : Tendsto f atTop atTop := Real.tendsto_log_atTop.comp
    (Planned.CalibratedMixedHistory.Bridge.reach R.family.path.levels)
  have small : (fun _ : ℕ => (1:ℝ)) =o[atTop] f :=
    isLittleO_of_tendsto (fun s eqn => ((logpos s).ne' eqn).elim)
      (tendsto_const_nhds.div_atTop grows)
  have cost := (small.sum_range (fun s => (logpos s).le)
    (by simpa only [logs] using S.divergent)).tendsto_div_nhds_zero
  simpa only [sum_const,card_range,Nat.smul_one_eq_cast,logs] using cost

/-- Three measurements on each original finest torus recover the full finite
    inverse coupling to vanishing relative error, including the bare cutoff
    when N(q)=n(q). The color and period may depend on both q and the step. -/
theorem cumulative_bare_coupling {G : Gauge} (h : G.Simple) (R : Run G)
    (n N p : ℕ → ℕ) (i : ℕ → ℕ → G.ColorIndex) (k : ℕ → ℕ → ℕ)
    (hn : Tendsto n atTop atTop) (inside : ∀ q, n q ≤ N q) :
    let C := R.family
    let total := fun q => ∑ s ∈ range (n q), fundedTransverseSlope R (i q s) s (k q s)
    Tendsto (fun q => total q / C.S.scale (n q)) atTop (𝓝 (-G.slopeConstant)) ∧
    Tendsto (fun q => -(total q) / C.path.β (N q) (p q) (n q)) atTop (𝓝 1) := by
  intro C total
  obtain ⟨B,_,allRuns⟩ := absolute_determinant_intervals h
  obtain ⟨E,_,interval⟩ := allRuns R
  have bound (q : ℕ) :
      |total q + G.slopeConstant * C.S.scale (n q)| ≤ B * (n q : ℝ) + E := by
    simpa only [total,← range_eq_Ico,Schedule.scale_zero,sub_zero,Nat.sub_zero] using
      interval 0 (n q) (i q) (k q) (Nat.zero_le _)
  have grows : Tendsto (fun q => C.S.scale (n q)) atTop atTop := C.S.divergent.comp hn
  have vanishes : Tendsto (fun q => (B * (n q : ℝ) + E) / C.S.scale (n q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,add_div,mul_div_assoc,mul_zero,add_zero] using
      (((count_over_scale R).comp hn).const_mul B).add
        (grows.const_div_atTop E)
  have detLimit : Tendsto (fun q => total q / C.S.scale (n q)) atTop (𝓝 (-G.slopeConstant)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ vanishes
    filter_upwards [grows.eventually_gt_atTop 0] with q pos
    rw [Real.dist_eq,sub_neg_eq_add,div_add' _ _ _ pos.ne',abs_div,abs_of_pos pos]
    simpa only [mul_comm G.slopeConstant] using div_le_div_of_nonneg_right (bound q) pos.le
  have history : Tendsto (fun q => (C.path.β (N q) (p q) (n q) -
      C.path.levels.clock.hatBeta (n q)) / C.S.scale (n q)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hn.eventually (R.makes.wilson.running (ε/2) (half_pos hε)),
      grows.eventually_gt_atTop 0] with q run pos
    rw [Real.dist_0_eq_abs,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    exact (run (N q) (p q) (inside q)).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) pos)
  have beta : Tendsto (fun q => C.path.β (N q) (p q) (n q) / C.S.scale (n q))
      atTop (𝓝 G.slopeConstant) := by
    have initial : Tendsto (fun q => C.path.levels.clock.bar / C.S.scale (n q)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop grows
    have limit := (history.add initial).add_const G.slopeConstant
    rw [zero_add,zero_add] at limit
    apply limit.congr'
    filter_upwards [grows.eventually_ne_atTop 0] with q nz
    change (_ - (C.path.levels.clock.bar + G.slopeConstant * C.S.scale (n q))) / _ + _ / _ + _ = _
    field_simp [nz]
    ring
  have nz := (Gauge.slopeConstant_pos h).ne'
  have ratio := detLimit.neg.div beta nz
  rw [neg_neg,div_self nz] at ratio
  refine ⟨detLimit,ratio.congr' ?_⟩
  filter_upwards [grows.eventually_ne_atTop 0] with q pos
  change -(total q / C.S.scale (n q)) / (_ / C.S.scale (n q)) = _
  rw [← neg_div,div_div_div_cancel_right₀ pos]

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.cumulative_bare_coupling
