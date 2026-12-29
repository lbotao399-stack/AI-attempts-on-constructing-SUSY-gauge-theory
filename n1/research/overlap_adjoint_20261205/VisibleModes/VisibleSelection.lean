import VisibleModes.VisibleLimit

/-! Extra onsets within the prescribed order of choice. Every
allowed late candidate works. No lower bound on the successive
plateau exponents is used. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 3000000
variable {θ L : ℝ}

theorem visible_onset {ι : Type} [Finite ι] (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    (n : ι → ℕ) (C M : ι → ℝ) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i, ‖L^(-((1/((j:ℝ)+1))*(sea_u θ N:ℝ))) *
      visible_price (n i) (C i*(1+(N:ℝ))^(M i)) (sea_rho L θ N)‖ < 1/((j:ℝ)+1) := by
  refine eventually_all.mpr fun i => ?_
  have h := (visible_column_rate ht hθ hL (show 0 < 1/((j:ℝ)+1) by positivity)
    (n i) (C i) (M i)).norm
  rw [norm_zero] at h
  exact h.eventually_lt_const (by positivity)

theorem visible_candidate {ι : Type} [Finite ι] (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    (n : ι → ℕ) (C M : ι → ℝ) (j : ℕ) {Q : ℕ → Prop}
    (hq : ∃ᶠ N in atTop, Q N) :
    ∃ᶠ N in atTop, Q N ∧ ∀ i, ‖L^(-((1/((j:ℝ)+1))*(sea_u θ N:ℝ))) *
      visible_price (n i) (C i*(1+(N:ℝ))^(M i)) (sea_rho L θ N)‖ < 1/((j:ℝ)+1) :=
  hq.and_eventually (visible_onset ht hθ hL n C M j)

theorem visible_diagonal_rate (L u price : ℕ → ℝ)
    (hs : ∀ᶠ j in atTop, 1 < L j ∧ 0 ≤ u j ∧
      ‖(L j)^(-((1/((j:ℝ)+1))*u j)) * price j‖ ≤ 1/((j:ℝ)+1))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun j => (L j)^(-(c*u j)) * price j) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hs,tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hc]
    with j hj he
  refine le_trans ?_ hj.2.2
  have l := (zero_lt_one.trans hj.1).le
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg l _),
    Real.norm_of_nonneg (Real.rpow_nonneg l _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hj.1.le
    (neg_le_neg (mul_le_mul_of_nonneg_right he.le hj.2.1))) (norm_nonneg _)

#print axioms XuGap.visible_onset
#print axioms XuGap.visible_candidate
#print axioms XuGap.visible_diagonal_rate
end XuGap
