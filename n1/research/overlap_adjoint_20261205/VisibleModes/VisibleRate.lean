import VisibleModes.VisibleWitness

/-! The exact finite price multiplied by any exponential allowance
in the rounded column depth goes to zero, including all fixed
polynomial and inverse regulator losses. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 3000000
variable {θ L : ℝ}

theorem visible_rate (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    {c : ℝ} (hc : 0 < c) (n : ℕ) (C M J K : ℝ) :
    Tendsto (fun N : ℕ => ((1+(N:ℝ))^J * (sea_rho L θ N)^(-K) *
      L^(-(c*(sea_u θ N:ℝ)))) *
      visible_price n (C*(1+(N:ℝ))^M) (sea_rho L θ N)) atTop (𝓝 0) := by
  let q := 2*(n/2)+1
  have h := (sea_rapid_column ht hθ hL hc (K+((n/2:ℕ):ℝ)) (J+M*q)).const_mul
    ((visible_count n:ℝ) * C^q)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  have p := sea_rho_pos hL θ N
  rw [Real.rpow_add (by positivity : (0:ℝ) < 1+(N:ℝ)),
    Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 1+(N:ℝ)),
    neg_add,Real.rpow_add p,Real.rpow_neg p.le ((n/2:ℕ):ℝ),Real.rpow_natCast]
  dsimp only [visible_price,q]
  rw [div_pow]
  ring

theorem visible_column_rate (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    {c : ℝ} (hc : 0 < c) (n : ℕ) (C M : ℝ) :
    Tendsto (fun N : ℕ => L^(-(c*(sea_u θ N:ℝ))) *
      visible_price n (C*(1+(N:ℝ))^M) (sea_rho L θ N)) atTop (𝓝 0) := by
  simpa only [neg_zero,Real.rpow_zero,one_mul] using visible_rate ht hθ hL hc n C M 0 0

#print axioms XuGap.visible_rate
#print axioms XuGap.visible_column_rate
end XuGap
