import HiddenLaw

/-! # The two microscopic laws select opposite events on a geometric tower -/

namespace Paper.Occupied
open ConnectedCutoff Filter
open scoped Topology ContDiff
noncomputable section

variable {w : SU2 → ℝ} {x₀ b : ℝ} {β : ℕ → ℝ} {M L : ℕ+}

private theorem hidden_tower_radius (h₀ : 0 ≤ x₀) (hb : 0 < b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, 0 < scaleRadius (x₀ + j * b) ∧ scaleRadius (x₀ + j * b) ≤ δ := by
  have hx : ∀ᶠ j : ℕ in atTop, b * j ≤ x₀ + j * b := Eventually.of_forall fun j => by
    rw [mul_comm b]; exact le_add_of_nonneg_left h₀
  have ht := tendsto_atTop_mono' atTop hx (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  filter_upwards [ht.eventually scale_radius_bound,
    (scale_radius_tendsto hb hx).eventually (gt_mem_nhds hδ)] with j hp he
  exact ⟨hp.1,he.le⟩

theorem hiddenCollarRatio_geometric (hw : IsCutoff w) (M L : ℕ+) (hL : 1 < L.val)
    (h₀ : 0 ≤ x₀) (hb : 0 < b) (hβ : ∀ᶠ j in atTop, 0 ≤ β j ∧ β j ≤ 2 * (x₀ + j * b)) :
    ∀ᶠ j : ℕ in atTop, ‖hiddenCollarRatio (M * L ^ j) (β j) w (scaleRadius (x₀ + j * b))‖ ≤
      Real.exp (-(((M * L ^ j).val : ℝ) ^ 3 / 8192)) := by
  obtain ⟨δ,hδ,h⟩ := hidden_cutoff hw
  filter_upwards [hidden_tower_radius h₀ hb hδ, hβ,hidden_scale_geometric M L hL h₀ hb hβ]
    with j ht hj hA
  have hq := hiddenCollarRatio_smooth (M * L ^ j) ht.1 (h _ ht.2).1 hj.1 hw (h _ ht.2).2 hA
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hq

theorem hiddenCollarRatio_zero (hw : IsCutoff w) (M L : ℕ+) (hL : 1 < L.val)
    (h₀ : 0 ≤ x₀) (hb : 0 < b) (hβ : ∀ᶠ j in atTop, 0 ≤ β j ∧ β j ≤ 2 * (x₀ + j * b)) :
    Tendsto (fun j : ℕ => hiddenCollarRatio (M * L ^ j) (β j) w (scaleRadius (x₀ + j * b)))
      atTop (𝓝 0) := by
  have hi : Tendsto (fun j : ℕ => ((M * L ^ j).val : ℝ)) atTop atTop := by
    simp only [PNat.mul_coe,PNat.pow_coe,Nat.cast_mul,Nat.cast_pow]
    exact (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (L.val : ℝ) by exact_mod_cast hL)
      ).const_mul_atTop (Nat.cast_pos.mpr M.pos)
  have he := ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hi).atTop_div_const
    (by norm_num : (0 : ℝ) < 8192)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)) (Eventually.of_forall fun _ => norm_nonneg _)
    (hiddenCollarRatio_geometric hw M L hL h₀ hb hβ)

/-- Retuning the hard action at every level leaves this test unchanged.
There is no implication here for tests that only depend on retained fields. -/
theorem hiddenCollarRatio_separation (hw : IsCutoff w) (M L : ℕ+) (hL : 1 < L.val)
    (h₀ : 0 ≤ x₀) (hb : 0 < b) (hβ : ∀ᶠ j in atTop, 0 ≤ β j ∧ β j ≤ 2 * (x₀ + j * b))
    (d : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j)) :
    Tendsto (fun j : ℕ =>
      hiddenCollarRatio (M * L ^ j) 0 (actionCutoff (scaleRadius (x₀ + j * b)) (d j) (f j))
        (scaleRadius (x₀ + j * b)) -
      hiddenCollarRatio (M * L ^ j) (β j) w (scaleRadius (x₀ + j * b))) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℂ))).sub (hiddenCollarRatio_zero hw M L hL h₀ hb hβ)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hidden_tower_radius h₀ hb (by norm_num : (0:ℝ) < 1/2000)] with j ht
  rw [hiddenCollarRatio_hard _ _ (hf j) ht.1 ht.2]

end
end Paper.Occupied
