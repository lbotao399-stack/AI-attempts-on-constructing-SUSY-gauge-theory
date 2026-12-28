import MagneticScale

/-!
# Uniform delay for each fixed loss in the chart radius
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Filter Topology
variable {x C r : ℝ} {n : ℕ}

theorem large_log_power (C b : ℝ) (hb : 0 < b) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, C*(1+(blockRadius x:ℝ))^k <
      Real.exp (b*(Real.log (Real.log x))^2) := by
  filter_upwards [eventually_gt_atTop 1,loglog_large.eventually (eventually_ge_atTop 1),
    loglog_large.eventually (eventually_ge_atTop ((1+|C| * 3^k+2*k)/b))]
    with x hx h m
  let t := Real.log (Real.log x)
  have e : Real.exp t = Real.log x := Real.exp_log (Real.log_pos hx)
  have h1 : 1 ≤ (Real.log x)^2 := by
    have u := Real.add_one_le_exp t
    rw [e] at u
    have l : 1 ≤ Real.log x := by linarith only [h,u]
    exact one_le_pow₀ l
  have lim : 1+(blockRadius x:ℝ) ≤ 3*Real.exp (2*t) := by
    rw [two_mul,Real.exp_add,e]
    have a := Nat.ceil_lt_add_one (sq_nonneg (Real.log x))
    unfold blockRadius
    linarith only [a,h1]
  have cost : 1+|C| * 3^k+2*k ≤ b*t := by
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp m
  have p : 0 ≤ t := by linarith only [h]
  have q : 1+|C| * 3^k ≤ (1+|C| * 3^k)*t :=
    le_mul_of_one_le_right (by positivity) h
  calc
    _ ≤ |C| * (1+(blockRadius x:ℝ))^k := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |C| * (3*Real.exp (2*t))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lim _) (abs_nonneg _)
    _ = (|C| * 3^k)*Real.exp (k*(2*t)) := by rw [mul_pow,Real.exp_nat_mul,mul_assoc]
    _ < Real.exp (1+|C| * 3^k) * Real.exp (k*(2*t)) := by
      exact mul_lt_mul_of_pos_right (by linarith only [Real.add_one_le_exp (1+|C| * 3^k)])
        (Real.exp_pos _)
    _ ≤ _ := by
      rw [←Real.exp_add,Real.exp_le_exp]
      change _ ≤ b*t^2
      linarith only [mul_le_mul_of_nonneg_right cost p,q]

theorem side_late (C : ℝ) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, C*(1+(blockRadius x:ℝ))^k < targetSide x := by
  filter_upwards [large_log_power C 1 one_pos k,eventually_gt_atTop 1,
    loglog_large.eventually (eventually_ge_atTop 512)] with x h p q
  rw [one_mul] at h
  exact h.trans_le (side_growth p q)

theorem target_tendsto : Tendsto targetSide atTop atTop := by
  refine tendsto_atTop.2 (fun C => ?_)
  filter_upwards [side_late C 0] with x h
  simpa using h.le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.large_log_power
#print axioms XuGap.MagneticGrid.side_late
#print axioms XuGap.MagneticGrid.target_tendsto
