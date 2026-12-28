import LeastPeriod

/-!
# Both strict chart inequalities and the remaining volume cost
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Filter Topology
variable {x C r : ℝ} {n : ℕ}

theorem weak_price (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, targetSide x ≤ n → C*(n:ℝ)⁻¹^2 < weak x := by
  filter_upwards [eventually_gt_atTop 0,large_log_power C (1/4) (by norm_num) 0] with x p h
  intro n u
  have hn := (target_positive x).trans_le u
  have q : 0 ≤ weak x := by unfold weak; positivity
  have e : C < (targetSide x)^2 * weak x := by
    rw [weak_identity p,div_eq_inv_mul]
    simpa [one_div] using h
  rw [inv_pow,←div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm (weak x)]
  exact e.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (target_positive x).le u _) q)

theorem repair_price (C : ℝ) (p : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, targetSide x ≤ n → C*(n:ℝ)⁻¹^2 < r := by
  filter_upwards [target_tendsto.eventually (eventually_gt_atTop (C/r)),
    target_tendsto.eventually (eventually_ge_atTop 1)] with x h k
  intro n hn
  have y : 1 ≤ (n:ℝ) := k.trans hn
  have z : 0 < (n:ℝ) := zero_lt_one.trans_le y
  rw [inv_pow,←div_eq_mul_inv,div_lt_iff₀ (by positivity),mul_comm r]
  exact (div_lt_iff₀ p).mp (h.trans_le (hn.trans (by nlinarith)))

theorem weak_and_repair (C : ℝ) (p : 0 < r) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, targetSide x ≤ n → C*(n:ℝ)⁻¹^2 < min (weak x) r := by
  filter_upwards [weak_price C,repair_price C p] with x h k
  exact fun n hn => lt_min (h n hn) (k n hn)

theorem volume_budget (p : 0 < x) (h : (n:ℝ) < 3*targetSide x)
    (w : ℝ) (hw : w ≤ unitGrowth x/x) :
    (n:ℝ)^4*w ≤ 81*Real.exp (-((Real.log (Real.log x))^2)/2) := by
  rw [←weight_identity p]
  refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (n:ℝ)^4)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le _)
    (div_nonneg (Real.exp_pos _).le p.le)

theorem volume_vanish :
    Tendsto (fun x : ℝ => 81*Real.exp (-((Real.log (Real.log x))^2)/2)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (Real.log (Real.log x))^2 / 2) atTop atTop := by
    refine tendsto_atTop.2 (fun C => ?_)
    filter_upwards [loglog_large.eventually (eventually_ge_atTop (2*C)),
      loglog_large.eventually (eventually_ge_atTop 1)] with x u v
    nlinarith
  have t := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
  simpa [Function.comp_def,neg_div] using t.const_mul (81:ℝ)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.weak_price
#print axioms XuGap.MagneticGrid.repair_price
#print axioms XuGap.MagneticGrid.weak_and_repair
#print axioms XuGap.MagneticGrid.volume_budget
#print axioms XuGap.MagneticGrid.volume_vanish
