import EnergySlab

/-! # Sign of the stress constant in the fixed Ward normalization

The input is the slab identity with a uniform quadratic spatial remainder,
a positive decreasing transfer reading and two bounds on its far term.
The translation coefficient is positive. No spectral gap occurs.
-/
namespace Paper
open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section

theorem ward_energy_sign {a e t C : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (hc : 0 ≤ C)
    (A G h : ℝ → ℝ → ℝ)
    (hs : ∀ᶠ R in atTop,
      0 ≤ A R t ∧ (∀ s ∈ Icc 1 t, G R s ≤ 0) ∧
      IntervalIntegrable (G R) volume 1 t ∧ IntervalIntegrable (h R) volume 0 1 ∧
      (∀ s ∈ Ioc (0:ℝ) 1, h R s ≤ C / R^2 * s ^ (-13/4:ℝ)) ∧
      (∀ s ∈ Ioc (0:ℝ) 1, |h R s - h R 0| ≤ C * R^2 * s^2) ∧
      |2 * A R t - 2*a*e - 2 * (∫ s in (0:ℝ)..1, h R s) -
        2 * (∫ s in (1:ℝ)..t, G R s)| ≤ C/R^2) :
    0 ≤ e := by
  have hx : Tendsto (fun x : ℝ => x^5) atTop atTop := tendsto_pow_atTop (by decide)
  have hlim : Tendsto (fun x : ℝ => 2*a*e + 8*C/x + C/(x^5)^2) atTop (𝓝 (2*a*e)) := by
    have h₁ := tendsto_const_nhds (x:=2*a*e) (f:=atTop (α:=ℝ))
    have h₂ := tendsto_const_nhds (x:=8*C) (f:=atTop (α:=ℝ))
    have h₃ := tendsto_const_nhds (x:=C) (f:=atTop (α:=ℝ))
    simpa using (h₁.add (h₂.div_atTop tendsto_id)).add
      (h₃.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hx))
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*a by positivity)
  apply ge_of_tendsto hlim
  filter_upwards [hx.eventually hs,eventually_ge_atTop (1:ℝ)] with x he h1
  obtain ⟨hp,hg,hg',hi,hf,hd,hb⟩ := he
  have hn : (∫ s in (1:ℝ)..t, G (x^5) s) ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on ht hg'
      (intervalIntegrable_const (c:=(0:ℝ))) hg
  have hu := energy_slab_bound hc h1 _ hi hf hd
  have hr := (abs_le.mp hb).2
  change 0 ≤ 2*a*e + 8*C/x + C/(x^5)^2
  rw [show 8*C/x = 2*(4*C/x) by ring]
  linarith

end
end Paper
