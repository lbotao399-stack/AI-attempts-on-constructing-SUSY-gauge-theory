import XuGap.Sprint03Private

/-! Singular multipliers on the same event as the marked word. This requires
neither differentiation of a flag nor independence of the two observations. -/
noncomputable section
open MeasureTheory Filter Set
namespace XuGap.Sprint03

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G r : Ω → ℝ}

/-- The mass price outside the truncation is the actual marked mass on S.
In particular an exponential flag saving only loses half its exponent after
optimizing R. -/
theorem event_inverse (hg : Integrable G μ) (hp : ∀ x, 0 ≤ G x)
    (hr : Measurable r) (hn : ∀ x, 0 ≤ r x)
    {Q : ℝ} (tubePrice : ∀ s : ℝ, 0 < s → (∫ x in {x | r x ≤ s}, G x ∂μ) ≤ Q * s ^ 2)
    {R : ℝ} (hR : 0 < R) {S : Set Ω} :
    IntegrableOn (fun x => G x / r x) S μ ∧
    (∫ x in S, G x / r x ∂μ) ≤ 4 * Q * R + (∫ x in S, G x ∂μ) / R := by
  apply inverse_L1 hg.restrict hp hr hn _ hR
  intro s hs
  rw [Measure.restrict_restrict (measurableSet_le hr measurable_const)]
  exact (setIntegral_mono_set hg.integrableOn (Eventually.of_forall hp)
    (Eventually.of_forall fun x hx => hx.1)).trans (tubePrice s hs)

/-- The same tube bound controls the cost of a transition layer of
width s with a derivative of order 1/s. -/
theorem transition
    {Q : ℝ} (tubePrice : ∀ s : ℝ, 0 < s → (∫ x in {x | r x ≤ s}, G x ∂μ) ≤ Q * s ^ 2)
    {s : ℝ} (hs : 0 < s) :
    (∫ x in {x | r x ≤ 2*s}, G x / s ∂μ) ≤ 4 * Q * s := by
  rw [integral_div, div_le_iff₀ hs]
  exact (tubePrice (2*s) (by positivity)).trans (le_of_eq (by ring))

/-- Marked mass of the union of two small-radius events. -/
theorem paired_tube (hg : Integrable G μ) (hp : ∀ x, 0 ≤ G x)
    {r₁ r₂ σ : Ω → ℝ} (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    {Q₁ Q₂ : ℝ}
    (t₁ : ∀ s : ℝ, 0 < s → (∫ x in {x | r₁ x ≤ s}, G x ∂μ) ≤ Q₁ * s ^ 2)
    (t₂ : ∀ s : ℝ, 0 < s → (∫ x in {x | r₂ x ≤ s}, G x ∂μ) ≤ Q₂ * s ^ 2)
    (small : ∀ x, min (r₁ x) (r₂ x) ≤ 2 * σ x) (s : ℝ) (hs : 0 < s) :
    (∫ x in {x | σ x ≤ s}, G x ∂μ) ≤ (4 * (Q₁ + Q₂)) * s ^ 2 := by
  let A := {x | r₁ x ≤ 2*s}
  let B := {x | r₂ x ≤ 2*s}
  have ma : MeasurableSet A := measurableSet_le hr₁ measurable_const
  have mb : MeasurableSet B := measurableSet_le hr₂ measurable_const
  have hsub : {x | σ x ≤ s} ⊆ A ∪ B := fun x hx =>
    min_le_iff.mp ((small x).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))
  have h : (∫ x in {x | σ x ≤ s}, G x ∂μ) ≤ ∫ x in A ∪ B, G x ∂μ :=
    setIntegral_mono_set hg.integrableOn (Eventually.of_forall hp) (Eventually.of_forall hsub)
  have hadd : (∫ x in A ∪ B, G x ∂μ) ≤ (∫ x in A, G x ∂μ) + ∫ x in B, G x ∂μ := by
    rw [← integral_indicator (ma.union mb), ← integral_indicator ma, ← integral_indicator mb,
      ← integral_add (hg.indicator ma) (hg.indicator mb)]
    apply integral_mono (hg.indicator (ma.union mb)) ((hg.indicator ma).add (hg.indicator mb))
    intro x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb, hp x]
  exact (h.trans hadd).trans ((add_le_add (t₁ (2*s) (by positivity)) (t₂ (2*s)
    (by positivity))).trans (le_of_eq (by ring)))

end XuGap.Sprint03
#print axioms XuGap.Sprint03.event_inverse
#print axioms XuGap.Sprint03.transition
#print axioms XuGap.Sprint03.paired_tube
