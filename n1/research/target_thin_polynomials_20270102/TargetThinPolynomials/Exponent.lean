import TargetThinPolynomials.Margin

/-! Exponential gain after a subexponential prefactor, with explicit slack. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ}
theorem eventually_small {ε : ℝ} (he : 0 < ε) (M : ℕ)
    (hz : Tendsto z atTop atTop) (r : ℕ → ℕ)
    (hr : ∀ n, ε * z n ≤ r n) :
    ∀ᶠ n in atTop, (M:ℝ)^2 * penalty (r n) ≤ 1 := by
  obtain ⟨Y,hY⟩ := beyond (D := (M:ℝ)^2) (a := 0) he zero_lt_one
  filter_upwards [hz.eventually (eventually_ge_atTop Y)] with n hn
  exact (hY _ hn M (r n) 0 le_rfl (hr n) (by simp)).1

theorem exp_slack {a : ℕ → ℝ} (h : slow z a)
    {δ θ : ℝ} (ht : θ < rate * δ) {r : ℕ → ℕ}
    (hr : ∀ n, δ * z n ≤ r n) :
    ∀ᶠ n in atTop, a n * Real.exp (-rate * r n) ≤ Real.exp (-θ * z n) := by
  filter_upwards [h _ (sub_pos.mpr ht)] with n hn
  have e := mul_le_mul_of_nonneg_left (hr n) rate_pos.le
  refine (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using hn)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [e]

theorem price_slack {a b : ℕ → ℝ} (ha : slow z a) (hb : slow z b)
    (hz : Tendsto z atTop atTop) (d M : ℕ) (f : ℝ)
    {δ θ : ℝ} (ht : θ < rate * δ) {r : ℕ → ℕ}
    (hr : ∀ n, δ * z n ≤ r n) :
    ∀ᶠ n in atTop, f * price (r n) d M (a n) (b n) ≤ Real.exp (-θ * z n) := by
  have hx := ((slow.const hz f).mul (((slow.const hz (602:ℝ)).mul
    (ha.mul ((slow.const hz ((2:ℝ)^(d/2))).mul hb))).mul (slow.const hz ((M:ℝ)^2))))
  simpa only [price, mul_assoc] using (exp_slack hx ht hr)

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.eventually_small
#print axioms TargetThinPolynomials.exp_slack
#print axioms TargetThinPolynomials.price_slack
