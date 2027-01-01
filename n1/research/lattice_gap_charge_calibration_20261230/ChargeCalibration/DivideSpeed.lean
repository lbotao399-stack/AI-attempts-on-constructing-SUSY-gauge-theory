import ChargeCalibration.Speed

namespace ChargeCalibration
open Filter Topology

/-- A lower bound on the speed is enough. No common limit or reciprocal
limit of the bare speeds is used. -/
theorem remove_speed {b : ℝ} {v f : ℕ → ℝ} (hb : 0 < b) (hv : ∀ j, b ≤ v j)
    (h : Tendsto (fun j => v j * f j) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have ha : Tendsto (fun j => |v j * f j| / b) atTop (𝓝 0) := by
    simpa using h.abs.div_const b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ ha
  intro j
  rw [Real.norm_eq_abs, le_div_iff₀ hb, abs_mul, abs_of_pos (hb.trans_le (hv j)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hv j) (abs_nonneg _)

theorem trace_limit {b κ Δ : ℝ} {v x B T E : ℕ → ℝ} (hb : 0 < b) (hv : ∀ j, b ≤ v j)
    (hx : Tendsto (fun j => x j + κ * v j) atTop (𝓝 0))
    (ht : Tendsto T atTop (𝓝 Δ)) (he : Tendsto E atTop (𝓝 0))
    (hid : ∀ᶠ j in atTop, -v j * B j = x j * T j + E j) :
    Tendsto B atTop (𝓝 (κ * Δ)) := by
  have h : Tendsto (fun j => v j * (B j - κ * T j)) atTop (𝓝 0) := by
    have h0 := ((hx.mul ht).add he).neg
    rw [zero_mul, zero_add, neg_zero] at h0
    apply h0.congr'
    filter_upwards [hid] with j hj
    linear_combination hj
  have hd := remove_speed hb hv h
  simpa only [sub_add_cancel, zero_add] using hd.add (ht.const_mul κ)

end ChargeCalibration

#print axioms ChargeCalibration.remove_speed
#print axioms ChargeCalibration.trace_limit
