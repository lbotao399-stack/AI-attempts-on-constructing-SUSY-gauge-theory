import ResidualLaw.SeaRapid

/-! The inner scale of PositiveHistory (9). Its decay absorbs every
fixed inverse power of the prescribed positive physical sea mass. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 2600000
variable {θ L : ℝ}


def sea_inner (L θ : ℝ) (N : ℕ) :=
  L^(-((⌈(sea_u θ N:ℝ)^(3/4:ℝ)⌉₊ : ℕ):ℝ))

theorem sea_inner_pos (hL : 1 < L) (θ : ℝ) (N : ℕ) : 0 < sea_inner L θ N :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hL) _

theorem sea_inner_cost (ht : 0 < θ) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, (K+1) * (sea_v θ N:ℝ) ≤ (⌈(sea_u θ N:ℝ)^(3/4:ℝ)⌉₊ : ℕ) := by
  have a : Tendsto (fun N : ℕ => (sea_u θ N:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_ceil _)
      ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)
  have b := (tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp a
  filter_upwards [a.eventually (eventually_ge_atTop 1),
    b.eventually (eventually_ge_atTop (2*(|K|+1)))] with N h1 h2
  change 2*(|K|+1) ≤ (sea_u θ N:ℝ)^(1/4:ℝ) at h2
  have h3 : (sea_v θ N:ℝ) ≤ 2*Real.sqrt (sea_u θ N:ℝ) := by
    have q : 1 ≤ Real.sqrt (sea_u θ N:ℝ) := Real.one_le_sqrt.mpr h1
    have w : (sea_v θ N:ℝ) < Real.sqrt (sea_u θ N:ℝ)+1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ (|K|+1) * (2*Real.sqrt (sea_u θ N:ℝ)) :=
      mul_le_mul (by linarith [le_abs_self K]) h3 (Nat.cast_nonneg _) (by positivity)
    _ = 2*(|K|+1)*Real.sqrt (sea_u θ N:ℝ) := by ring
    _ ≤ (sea_u θ N:ℝ)^(1/4:ℝ)*Real.sqrt (sea_u θ N:ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add (zero_lt_one.trans_le h1)]
      norm_num

theorem sea_inner_rapid (ht : 0 < θ) (hL : 1 < L) (K M : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^M * (sea_rho L θ N)^(-K) *
      sea_inner L θ N) atTop (𝓝 0) := by
  have l : 0 < L := zero_lt_one.trans hL
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ (sea_rho_rapid ht hL M)
  · have := sea_rho_pos hL θ N
    exact mul_nonneg (by positivity) (sea_inner_pos hL θ N).le
  · filter_upwards [sea_inner_cost ht K] with N h
    rw [mul_assoc,sea_inner,sea_rho,← Real.rpow_mul l.le,← Real.rpow_add l]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL.le (by linarith)) (by positivity)

#print axioms XuGap.sea_inner
#print axioms XuGap.sea_inner_pos
#print axioms XuGap.sea_inner_cost
#print axioms XuGap.sea_inner_rapid
end XuGap
