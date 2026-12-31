import Mathlib

/-!
# From a zero energy compression to the invariant mass gap

Xu §7, last paragraph. The measures are the vector spectral measures
of translations. Only their quadratic-form formula at the chosen cutoff
is needed. A single boost handles timelike and nonzero null momenta.
-/

noncomputable section

open MeasureTheory Filter Set

open scoped InnerProductSpace ENNReal

namespace XuGap

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Joint support of the translation spectral measures. -/
def jointSupport (μ : H → Measure (ℝ × V)) : Set (ℝ × V) :=
  {p | ∀ U : Set (ℝ × V), IsOpen U → p ∈ U → ∃ v, μ v U ≠ 0}

omit [NormedAddCommGroup V] in
/-- No part of any vector spectral measure lies in the forbidden energy band. -/
theorem measure_empty (μ : H → Measure (ℝ × V)) (HP : H →L[ℂ] H) {d : ℝ}
    (spectral : ∀ v, (∫⁻ p in {p : ℝ × V | p.1 ≤ d}, ENNReal.ofReal p.1 ∂μ v)
      = ENNReal.ofReal (⟪v, HP v⟫_ℂ).re)
    (h : HP = 0) (v : H) :
    μ v {p | 0 < p.1 ∧ p.1 ≤ d} = 0 := by
  have hz := spectral v
  simp only [h, zero_apply, inner_zero_right, Complex.zero_re,
    ENNReal.ofReal_zero] at hz
  have hae := (setLIntegral_eq_zero_iff (measurableSet_le measurable_fst measurable_const)
    (ENNReal.measurable_ofReal.comp measurable_fst)).mp hz
  apply measure_mono_null _ (ae_iff.mp hae)
  intro p hp
  exact fun hq => (ENNReal.ofReal_pos.mpr hp.1).ne' (hq hp.2)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
/-- A support point of positive energy must have energy at least the cutoff. -/
theorem energy_gap (μ : H → Measure (ℝ × V)) {d : ℝ}
    (h : ∀ v, μ v {p | 0 < p.1 ∧ p.1 ≤ d} = 0) {p : ℝ × V}
    (hp : p ∈ jointSupport μ) (hpos : 0 < p.1) : d ≤ p.1 := by
  by_contra! hn
  have hopen : IsOpen {q : ℝ × V | 0 < q.1 ∧ q.1 < d} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  obtain ⟨v,hv⟩ := hp _ hopen ⟨hpos,hn⟩
  apply hv
  refine measure_mono_null ?_ (h v)
  exact fun q hq => ⟨hq.1,hq.2.le⟩

/-- With boost parameter exp(rapidity) = (E + |p|) / d, the boosted energy
is (mass squared divided by d, plus d) divided by two. -/
theorem boost_energy {d E r : ℝ} (hd : 0 < d) (he : 0 < E) (hr : 0 ≤ r) :
    (((E+r)/d) * (E-r) + (E+r)/((E+r)/d)) / 2 =
      ((E^2 - r^2)/d + d)/2 := by
  have hsum : 0 < E+r := by positivity
  field_simp
  ring

omit [MeasurableSpace V] in
/-- The forward-cone condition, the longitudinal boosts of the support and
the energy exclusion imply the invariant mass conclusion following Xu's energy gap. -/
theorem invariant_gap (S : Set (ℝ × V)) {d : ℝ} (hd : 0 < d)
    (future : ∀ p ∈ S, ‖p.2‖ ≤ p.1)
    (boost : ∀ p ∈ S, ∀ u : ℝ, 0 < u → ∃ q ∈ S,
      q.1 = (u * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/u)/2)
    (energy : ∀ p ∈ S, 0 < p.1 → d ≤ p.1) :
    ∀ p ∈ S, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 := by
  intro p hp
  have hf := future p hp
  have hr := norm_nonneg p.2
  by_cases h : 0 < p.1
  · right
    obtain ⟨q,hq,hshift⟩ := boost p hp ((p.1 + ‖p.2‖)/d) (by positivity)
    rw [boost_energy hd h hr] at hshift
    have hm : 0 ≤ p.1^2 - ‖p.2‖^2 := by nlinarith
    have hqpos : 0 < q.1 := by rw [hshift]; positivity
    have hv := energy q hq hqpos
    rw [hshift] at hv
    have hdiv : d ≤ (p.1^2 - ‖p.2‖^2)/d := by linarith
    simpa only [sq] using (le_div_iff₀ hd).mp hdiv
  · left
    exact Prod.ext (by change p.1 = 0; linarith)
      (norm_eq_zero.mp (by linarith : ‖p.2‖ = 0))

end XuGap
