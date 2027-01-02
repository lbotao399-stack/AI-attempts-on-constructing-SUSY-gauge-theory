import CoreLocal
import CoreHaar

/-! # One scale, uniformly over all couplings in the flow window -/
set_option maxHeartbeats 550000
namespace Paper.Occupied
open ConnectedCutoff YM Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

theorem core_scale_ready (d K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 0 < scaleRadius x ∧ 1 ≤ x * scaleRadius x ^ 2 ∧
      scaleRadius x ^ 2 < δ ∧ K * (x * scaleRadius x ^ 6) ≤ 1 ∧
      ∀ b : ℝ, x/2 ≤ b → b ≤ 2*x → x/4 ≤ b-d ∧ b-d ≤ 2*(2*x) ∧ |b-d+d| ≤ 3*x := by
  have ht : Tendsto scaleRadius atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 5/12))
      (scale_radius_bound.mono fun _ h => h.1.le) (scale_radius_bound.mono fun _ h => h.2)
  have hm : Tendsto (fun x => K * (x * scaleRadius x ^ 6)) atTop (𝓝 0) := by
    have hi : Tendsto (fun x => x * scaleRadius x ^ 6) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2))
        ((eventually_ge_atTop (0:ℝ)).mono fun x hx => by positivity) scale_sixth_bound
    simpa using hi.const_mul K
  have hs : Tendsto (fun x => scaleRadius x ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
  filter_upwards [eventually_ge_atTop (1:ℝ),scale_radius_bound,core_radius_log_sq,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    hs.eventually (gt_mem_nhds hδ),hm.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (4*|d|)] with x hx hr hp hl ht' hk hd
  refine ⟨hx,hr.1,(one_le_pow₀ hl).trans hp,ht',hk,fun β h₁ h₂ => ?_⟩
  rw [abs_le]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hx,h₁,h₂,hd,neg_le_abs d,le_abs_self d]

theorem core_outside {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ β t : ℝ, 0 ≤ β → 0 ≤ t → ∀ g : SU2, t < size g →
      |coreSmooth β w g| ^ 6 ≤ M * Real.exp (-3 * β * t ^ 2) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hw.continuous.div_const (w 1)).continuousOn
  refine ⟨M^6,by positivity,fun β t hb ht g hg => ?_⟩
  have h : |w g / w 1| ≤ M := (Real.norm_eq_abs _).symm.trans_le (hM g (Set.mem_univ _))
  rw [coreSmooth,mul_div_assoc,abs_mul,abs_of_pos (Real.exp_pos _),mul_pow,
    ← Real.exp_nat_mul,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h 6) (Real.exp_le_exp.mpr
    (by push_cast; linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hg.le 2) hb]))
    (Real.exp_pos _).le (by positivity)

end
end Paper.Occupied
