import ScaleSum

/-! # Absorption in the scale budget before the first blocking step -/
namespace Paper.Occupied
open ConnectedCutoff Filter
open scoped Topology
noncomputable section

theorem price_decay {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ c : ℝ, |c| ≤ 2*x →
      A * scaleRadius x ^ 4 + |c| * (B * scaleRadius x ^ 5) ≤ ε / x := by
  have hlim : Tendsto (fun x : ℝ => A * x ^ (-(2/3:ℝ)) + 2*B * x ^ (-(1/12:ℝ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).const_mul A).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/12)).const_mul (2*B))
  filter_upwards [scale_radius_bound,eventually_gt_atTop (0:ℝ),hlim.eventually
    (ge_mem_nhds he)] with x h hx hy
  intro c hc
  rw [le_div_iff₀ hx,add_mul]
  have h₄ : scaleRadius x ^ 4 * x ≤ x ^ (-(2/3:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1.le h.2 4) hx.le).trans ?_
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add_one hx.ne']
    norm_num
  have h₅ : scaleRadius x ^ 5 * x * x ≤ x ^ (-(1/12:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h.1.le h.2 5) hx.le) hx.le).trans ?_
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add_one hx.ne',← Real.rpow_add_one hx.ne']
    norm_num
  refine le_trans ?_ hy
  refine add_le_add ?_ ?_
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₄ ha
  · have ht := h.1
    calc
      _ ≤ 2*x * (B * scaleRadius x ^ 5) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hx.le
      _ = 2*B * (scaleRadius x ^ 5 * x * x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)

end
end Paper.Occupied
