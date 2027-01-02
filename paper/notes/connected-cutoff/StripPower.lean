import StripResponse

/-! # Summing a dimension-four response over the actual boundary -/
namespace Paper.Reflection
open MeasureTheory Occupied Filter
open scoped Topology
noncomputable section
variable {N : ℕ+}

/-- A fixed logarithmic loss is allowed at each site. -/
theorem stripResponse_power (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (O : GaugeField (N*2) → Grassmann N) (ht : Tame O)
    (q : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites N, ‖stripResponse β hw O x t‖ ≤
      C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^4) :
    ‖stripCorrection β hw O‖ ≤
      (16*C) * (Real.log (N.val:ℝ)^q / (N.val:ℝ)) +
      (24576*C) * (Real.log (N.val:ℝ)^(2+q) / (N.val:ℝ)) := by
  have hn : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have h := Real.log_nonneg hn
  have hx := zero_lt_one.trans_le hn
  have hk := Nat.ceil_lt_add_one (show 0 ≤ 3072 * Real.log (N.val:ℝ)^2 by positivity)
  refine (stripResponse_bound β hw O ht (by positivity) hb).trans ?_
  push_cast
  calc
    _ ≤ 4 * (2 + (3072 * Real.log (N.val:ℝ)^2 + 1) * 2) * (N.val:ℝ)^3 *
        (C * Real.log (N.val:ℝ)^q / (N.val:ℝ)^4) := by gcongr
    _ = _ := by rw [pow_add]; field_simp; ring

theorem stripResponse_limit (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (β : ℕ → ℝ) (w : ℕ → SU2 → ℝ) (hw : ∀ j, IsCutoff (w j))
    (O : ∀ j, GaugeField (n j*2) → Grassmann (n j)) (q : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ j in atTop, Tame (O j) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ stripSites (n j),
        ‖stripResponse (β j) (hw j) (O j) x t‖ ≤
          C * Real.log ((n j).val:ℝ)^q / ((n j).val:ℝ)^4) :
    Tendsto (fun j => stripCorrection (β j) (hw j) (O j)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hl (r : ℕ) : Tendsto (fun j => Real.log ((n j).val:ℝ)^r / ((n j).val:ℝ))
      atTop (𝓝 0) := by
    have he : Tendsto (fun x : ℝ => Real.log x ^ r / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero
    exact he.comp ht
  have he := ((hl q).const_mul (16*C)).add ((hl (2+q)).const_mul (24576*C))
  rw [mul_zero,mul_zero,zero_add] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h] with j hj
  exact stripResponse_power (β j) (hw j) (O j) hj.1 q hc hj.2

end
end Paper.Reflection
