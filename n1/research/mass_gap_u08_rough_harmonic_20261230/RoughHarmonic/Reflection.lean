import RoughHarmonic.Midpoint

/-!
# The unmarked normalizer on a reflected neighborhood

An exceptional set and its reflected copy are removed together.
Only the reference measure on the small box has to be invariant.
The two density values can differ by an arbitrarily large factor.
-/
open Set MeasureTheory
namespace RoughHarmonic
variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]

theorem reflected_bad (box bad : Set Θ) (e : Θ ≃ᵐ Θ)
    (he : MeasurePreserving e (μ.restrict box) (μ.restrict box))
    (hd : MeasurableSet bad) (r : ℝ) (hb : μ.real bad ≤ r^4/4) :
    (μ.restrict box).real (bad ∪ e ⁻¹' bad) ≤ r^4/2 := by
  have hh : (μ.restrict box).real (e ⁻¹' bad) = (μ.restrict box).real bad := by
    unfold Measure.real
    rw [he.measure_preimage hd.nullMeasurableSet]
  have hs : (μ.restrict box).real bad ≤ r^4/4 := by
    rw [measureReal_restrict_apply hd]
    exact (measureReal_mono inter_subset_left).trans hb
  exact (measureReal_union_le _ _).trans (by rw [hh]; linarith only [hs])

/-- The factor of two from adding a pair cancels when both terms
are integrated against the reference measure on the small box. -/
theorem reflected_floor (box bad : Set Θ) (e : Θ ≃ᵐ Θ) (w p : Θ → ℝ)
    (A r W : ℝ) (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hw : ∀ y, 0 ≤ w y) (hp : ∀ y, 0 ≤ p y)
    (hv : Integrable (fun y => w y * p y) μ)
    (hb : MeasurableSet box) (hd : MeasurableSet bad)
    (hvol : r^4 ≤ μ.real box) (hbad : μ.real bad ≤ r^4/4)
    (hem : MapsTo e box box)
    (he : MeasurePreserving e (μ.restrict box) (μ.restrict box))
    (hl : ∀ y ∈ box, 2 * W ≤ w y + w (e y))
    (hf : ∀ y ∈ box, y ∉ bad → A * r^4 ≤ p y) :
    A * W * r^8 / 2 ≤ ∫ y, w y * p y ∂μ := by
  let ν := μ.restrict box
  let v := fun y => w y * p y
  let s := bad ∪ e ⁻¹' bad
  have hs : MeasurableSet s := hd.union (e.measurable hd)
  have hsize : r^4 ≤ ν.real box := by
    simpa only [ν, measureReal_restrict_apply hb, inter_self] using hvol
  have hn : ∀ y, 0 ≤ v y := fun y => mul_nonneg (hw y) (hp y)
  have hi : Integrable v ν := hv.restrict
  have hi' : Integrable (fun y => v (e y)) ν :=
    (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hpoint : ∀ y ∈ box \ s, (2*A*W)*r^4 ≤ v y + v (e y) := by
    rintro y ⟨hy, hys⟩
    have h₁ := hf y hy (fun h => hys (Or.inl h))
    have h₂ := hf (e y) (hem hy) (fun h => hys (Or.inr h))
    calc
      _ = (2*W) * (A*r^4) := by ring
      _ ≤ (w y + w (e y)) * (A*r^4) := mul_le_mul_of_nonneg_right (hl y hy) (by positivity)
      _ = w y * (A*r^4) + w (e y) * (A*r^4) := add_mul _ _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ (hw _))
        (mul_le_mul_of_nonneg_left h₂ (hw _))
  have h := HarmonicPencil.vacuum_floor ν (fun y => v y + v (e y)) box s r (2*A*W)
    (hi.add hi') (fun y => add_nonneg (hn _) (hn _)) hb hs hsize
    (reflected_bad box bad e he hd r hbad) (by positivity) hpoint
  rw [integral_add hi hi', he.integral_comp' v] at h
  have hsubset : (∫ y, v y ∂ν) ≤ ∫ y, v y ∂μ :=
    setIntegral_le_integral hv (Filter.Eventually.of_forall hn)
  change _ ≤ ∫ y, v y ∂μ
  linarith only [h, hsubset]

end RoughHarmonic

#print axioms RoughHarmonic.reflected_bad
#print axioms RoughHarmonic.reflected_floor
