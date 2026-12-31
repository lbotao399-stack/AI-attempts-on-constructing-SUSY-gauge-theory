import ChargeLimit.UltravioletTail

/-! Every simultaneous majorant of the strictly separated point
values must tend to infinity. This does not force divergence for
a single fixed ordered test. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}
variable {s : ℕ → ℝ} {b B δ : ℝ}

theorem high_points {ι : Type} {l : Filter ι} {R : ι → Regulators} {j : ι → ℕ}
    (hs : Tendsto s atTop (𝓝[>] 0)) (hp : ∀ q, 0 < s q) (hd : 0 < δ)
    (h : ∀ᶠ q in atTop, ∀ᶠ u in l, Large b B δ (s q) (R u) (j u)) (M : ℝ) :
    ∀ᶠ q in atTop, ∀ᶠ u in l, ∃ x, Separated b B (s q)
      (sample ((R u).a (j u)) x) ∧ M < ‖point (R u) (j u) x‖ := by
  have he := (decay.comp hs).mul_const M
  rw [zero_mul] at he
  filter_upwards [h,he.eventually (gt_mem_nhds hd)] with q hq ht
  filter_upwards [hq] with u hu
  obtain ⟨x,hx,hw⟩ := hu
  exact ⟨x,hx,lt_of_mul_lt_mul_left (lt_trans ht hw) (factor_nonneg (hp q))⟩

theorem must_grow {ι : Type} {l : Filter ι} {R : ι → Regulators} {j : ι → ℕ}
    (hs : Tendsto s atTop (𝓝[>] 0)) (hp : ∀ q, 0 < s q) (hb : 0 < b) (hd : 0 < δ)
    (h : ∀ᶠ q in atTop, ∀ᶠ u in l, Large b B δ (s q) (R u) (j u))
    (A : ι → ℝ) (ha : ∀ᶠ u in l, ∀ x, x 0 ≠ x 1 → ‖point (R u) (j u) x‖ ≤ A u) :
    Tendsto A l atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨q,hq⟩ := (high_points hs hp hd h M).exists
  filter_upwards [hq,ha] with u hu he
  obtain ⟨x,hx,hl⟩ := hu
  refine hl.le.trans (he x ?_)
  intro e
  have h0 := hx.later
  have h1 := hx.earlier
  simp only [sample,e] at h0 h1
  linarith [mul_pos hb (hp q)]

end ChargeLimit.Ultraviolet
