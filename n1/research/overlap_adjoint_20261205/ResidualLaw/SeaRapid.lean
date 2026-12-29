import ResidualLaw.SeaDecay

/-! All three allowances in Start (2) with the literal rounded
parameters. The exponent M can carry any polynomial loss and any
additional inverse-power target. -/
noncomputable section
open Filter Real Topology
namespace XuGap
set_option maxHeartbeats 2600000
variable {θ L : ℝ}


theorem sea_rho_pos (hL : 1 < L) (θ : ℝ) (N : ℕ) : 0 < sea_rho L θ N :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hL) _

theorem sea_rho_le (hL : 1 < L) (θ : ℝ) (N : ℕ) : sea_rho L θ N ≤ 1 := by
  rw [sea_rho]
  exact (Real.rpow_le_rpow_of_exponent_le hL.le
    (neg_nonpos.mpr (Nat.cast_nonneg _))).trans_eq (Real.rpow_zero _)

theorem sea_rho_rapid (ht : 0 < θ) (hL : 1 < L) (M : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^M * sea_rho L θ N) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using sea_rapid_power ht hL zero_lt_one M

theorem sea_rapid_column (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    {c : ℝ} (hc : 0 < c) (K M : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^M * (sea_rho L θ N)^(-K) *
      L^(-(c*(sea_u θ N:ℝ)))) atTop (𝓝 0) := by
  have l : 0 < L := zero_lt_one.trans hL
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ (sea_rho_rapid ht hL M)
  · have := sea_rho_pos hL θ N
    positivity
  · filter_upwards [sea_ceil_cost ht hθ hc K] with N h
    rw [mul_assoc,sea_rho,← Real.rpow_mul l.le,← Real.rpow_add l]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [h.1])

theorem sea_rapid_spacing (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (s : ℕ) (K M : ℝ) :
    Tendsto (fun N : ℕ => (1+(N:ℝ))^M * (sea_rho L θ N)^(-K) *
      (sea_spacing L a s N)^b) atTop (𝓝 0) := by
  have l : 0 < L := zero_lt_one.trans hL
  have e := (sea_rho_rapid ht hL M).mul_const (a^b * L^((s:ℝ)*b))
  rw [zero_mul] at e
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ e
  · have := sea_rho_pos hL θ N
    unfold sea_spacing
    positivity
  · filter_upwards [sea_ceil_cost ht hθ hb K] with N h
    rw [sea_rho,sea_spacing,Real.mul_rpow ha.le (Real.rpow_nonneg l.le _),
      ← Real.rpow_mul l.le,← Real.rpow_mul l.le]
    have h1 : L^(-(sea_v θ N:ℝ)* -K) * L^(((s:ℝ)-(N:ℝ))*b) ≤
        L^(-(sea_v θ N:ℝ)) * L^((s:ℝ)*b) := by
      rw [← Real.rpow_add l,← Real.rpow_add l]
      exact Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [h.2])
    convert mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1+(N:ℝ))^M * a^b by positivity) using 1 <;> ring

theorem sea_prescription (ht : 0 < θ) (hθ : θ < 1) (hL : 1 < L)
    {a : ℝ} (ha : 0 < a) (s : ℕ) :
    Tendsto (sea_rho L θ) atTop (𝓝 0) ∧ Tendsto (sea_spacing L a s) atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, 0 < sea_spacing L a s N * sea_rho L θ N ∧
      sea_spacing L a s N * sea_rho L θ N ≤ 1 := by
  have p : Tendsto (sea_rho L θ) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul] using sea_rho_rapid ht hL 0
  have q : Tendsto (sea_spacing L a s) atTop (𝓝 0) := by
    simpa only [neg_zero,Real.rpow_zero,Real.rpow_one,one_mul] using
      sea_rapid_spacing ht hθ hL zero_lt_one ha s 0 0
  refine ⟨p,q,?_⟩
  filter_upwards [q.eventually (gt_mem_nhds zero_lt_one)] with N hN
  have hs : 0 < sea_spacing L a s N :=
    mul_pos ha (Real.rpow_pos_of_pos (zero_lt_one.trans hL) _)
  exact ⟨mul_pos hs (sea_rho_pos hL θ N),
    (mul_le_of_le_one_right hs.le (sea_rho_le hL θ N)).trans hN.le⟩

#print axioms XuGap.sea_rho_pos
#print axioms XuGap.sea_rho_le
#print axioms XuGap.sea_rho_rapid
#print axioms XuGap.sea_rapid_column
#print axioms XuGap.sea_rapid_spacing
#print axioms XuGap.sea_prescription
end XuGap
