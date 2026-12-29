import ResidualLaw.SeaCeiling

/-! Every fixed power of one plus the candidate depth is absorbed
by a fixed positive fraction of the second ceiling. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 2600000
variable {θ L : ℝ}


theorem sea_log_cost (ht : 0 < θ) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, M * log (1+(N:ℝ)) ≤ c * (sea_v θ N:ℝ) := by
  let d := c / (2 * (|M|+1))
  have hd : 0 < d := by unfold d; positivity
  have p := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (by positivity : 0 < θ/2)).bound hd)
  filter_upwards [p,eventually_ge_atTop (2:ℕ)] with N h hN
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have he : (0:ℝ) < N := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (Real.rpow_nonneg he.le _)] at h
  have ha : log (1+(N:ℝ)) ≤ 2 * (d * (sea_v θ N:ℝ)) := by
    have a : 1 + (N:ℝ) ≤ (N:ℝ) * (N:ℝ) := by nlinarith
    have b := Real.log_le_log (by positivity : (0:ℝ) < 1 + N) a
    rw [Real.log_mul he.ne' he.ne'] at b
    linarith [h.trans (mul_le_mul_of_nonneg_left (sea_ceiling_low θ N) hd.le)]
  have hb : 0 ≤ log (1+(N:ℝ)) := Real.log_nonneg (by linarith)
  refine (mul_le_mul_of_nonneg_right ((le_abs_self M).trans
    (le_add_of_nonneg_right zero_le_one)) hb).trans ?_
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ |M|+1)).trans_eq ?_
  have hm : 0 < |M|+1 := by positivity
  unfold d
  field_simp
  ring

theorem sea_basic_decay (ht : 0 < θ) {c : ℝ} (hc : 0 < c) (M : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^M * exp (-(c * (sea_v θ N:ℝ))))
      atTop (𝓝 0) := by
  have e (N : ℕ) : (1+(N:ℝ))^M = exp (log (1+(N:ℝ)) * M) :=
    Real.rpow_def_of_pos (by positivity) _
  simp_rw [e,← Real.exp_add]
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.2
  intro b
  filter_upwards [sea_log_cost ht (half_pos hc) M,
    (sea_v_large ht).eventually (eventually_ge_atTop (-b / (c/2)))] with N hn hv
  have q := (div_le_iff₀ (half_pos hc)).mp hv
  linarith

theorem sea_rapid_power (ht : 0 < θ) (hL : 1 < L) {b : ℝ} (hb : 0 < b) (M : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^M * (sea_rho L θ N)^b) atTop (𝓝 0) := by
  have e := Real.log_pos hL
  have l : 0 < L := zero_lt_one.trans hL
  refine (sea_basic_decay ht (mul_pos hb e) M).congr' ?_
  filter_upwards with N
  rw [sea_rho,← Real.rpow_mul l.le,Real.rpow_def_of_pos l]
  ring_nf

#print axioms XuGap.sea_log_cost
#print axioms XuGap.sea_basic_decay
#print axioms XuGap.sea_rapid_power
end XuGap
