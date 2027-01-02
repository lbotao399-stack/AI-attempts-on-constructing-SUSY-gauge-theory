import TargetThinPolynomials.Contact

/-! The separated comparison tends to zero at every sufficiently large fixed projection radius. -/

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
variable {β' : ℕ → ℕ → ℝ}
theorem vanishing (hc : IsCutoff c) (hd : ∀ m, 0 < p m)
    (hk : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ m l k, slow (fun n => (K m n : ℝ)) (fun n => Z m n l k))
    (hf : ∀ m, observed (fun n => (K m n : ℝ)) m F)
    (hβ : ∀ m q, centerAt c K β' m q)
    (m : ℕ) (w : Word X.R) (hs : Separate (p m) w) :
    ∀ᶠ t in atTop, Tendsto (fun n => projected X c β' m n t w - X.value c β' m n w)
      atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hs⟩ := hs
  obtain ⟨t₀,q,hq⟩ := contact (β' := β') hc (hd m) (hk m) aX h (hZ m) (hf m) w
  obtain ⟨θ,hpos,ht⟩ := exists_between (mul_pos rate_pos
    (div_pos hδ (mul_pos zero_lt_two (hd m))))
  filter_upwards [eventually_ge_atTop t₀] with t he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun n => norm_nonneg _)
    (hq t he (hβ m _) δ hδ hs θ ht)
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((hk m).const_mul_atTop hpos))

theorem bound_congr {f g : ℕ → ℂ} (e : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    (∃ B : ℝ, ∀ᶠ n in atTop, ‖f n‖ ≤ B) ↔ (∃ B : ℝ, ∀ᶠ n in atTop, ‖g n‖ ≤ B) := by
  have h := (Metric.tendsto_nhds.mp e 1 zero_lt_one)
  constructor <;> rintro ⟨B,hB⟩ <;> refine ⟨1+B,?_⟩ <;>
    filter_upwards [h,hB] with n hn hbn <;> rw [dist_zero_right] at hn
  · have h₁ := norm_sub_le (f n) (f n - g n)
    rw [sub_sub_cancel] at h₁
    exact h₁.trans (by linarith)
  · have h₁ := norm_add_le (f n - g n) (g n)
    rw [sub_add_cancel] at h₁
    exact h₁.trans (add_le_add hn.le hbn)

theorem limit_congr {f g : ℕ → ℂ} (e : Tendsto (fun n => f n - g n) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (v : ℂ) :
    Tendsto (f ∘ φ) atTop (𝓝 v) ↔ Tendsto (g ∘ φ) atTop (𝓝 v) := by
  constructor
  · intro h
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using h.sub (e.comp hφ)
  · intro h
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using (e.comp hφ).add h

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.vanishing
#print axioms TargetThinPolynomials.bound_congr
#print axioms TargetThinPolynomials.limit_congr
