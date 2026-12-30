import RoughHarmonic.Reflection

/-!
# Uniform transfer on a single complete fibre

Only the positive unmarked integral over the entire box is used as a
denominator. The comparison neighborhoods need not depend measurably
on their centers.
-/
open MeasureTheory Set
namespace RoughHarmonic

/-- A density along a normalized comparison segment, including both endpoints. -/
def SegmentTest (left center right : ℝ) : Prop :=
  ∃ w f' f'' : ℝ → ℝ, w (-1) = left ∧ w 0 = center ∧ w 1 = right ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, 0 < w t) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun s => Real.log (w s)) (f' t) t) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt f' (f'' t) t) ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, -2 ≤ f'' t)

theorem tested_pair (l c r : ℝ) (h : SegmentTest l c r) :
    2 * (Real.exp (-1) * c) ≤ l + r := by
  obtain ⟨w, f', f'', rfl, rfl, rfl, hw, h₁, h₂, hb⟩ := h
  exact density_pair w f' f'' hw h₁ h₂ hb

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsFiniteMeasure μ]

def LocalTest (μ : Measure Θ) (w : Θ → ℝ) (x : Θ) (r : ℝ) : Prop :=
  ∃ (box : Set Θ) (e : Θ ≃ᵐ Θ), MeasurableSet box ∧ r^4 ≤ μ.real box ∧
    MapsTo e box box ∧ MeasurePreserving e (μ.restrict box) (μ.restrict box) ∧
    ∀ y ∈ box, SegmentTest (w y) (w x) (w (e y))

theorem density_cap (bad : Set Θ) (w p : Θ → ℝ) (A r : ℝ)
    (hA : 0 < A) (hr : 0 < r) (hw : ∀ y, 0 ≤ w y) (hp : ∀ y, 0 ≤ p y)
    (hv : Integrable (fun y => w y * p y) μ) (hd : MeasurableSet bad)
    (hbad : μ.real bad ≤ r^4/4) (hf : ∀ y ∉ bad, A * r^4 ≤ p y)
    (x : Θ) (hx : LocalTest μ w x r) :
    w x ≤ (2 / (A * Real.exp (-1) * r^8)) * ∫ y, w y * p y ∂μ := by
  obtain ⟨box, e, hb, hsize, he, hμ, ht⟩ := hx
  have h := reflected_floor box bad e w p A r (Real.exp (-1) * w x) hA.le
    (mul_nonneg (Real.exp_pos _).le (hw x)) hw hp hv hb hd hsize hbad he hμ
    (fun y hy => tested_pair _ _ _ (ht y hy)) (fun y _ => hf y)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < A * Real.exp (-1) * r^8)).mpr
  linarith only [h]

/-- The source input is a pointwise estimate on the marked integrand
with the low Pfaffian already included exactly once. -/
theorem marked_bound (bad event : Set Θ) (w p src : Θ → ℝ) (A r V B : ℝ)
    (hA : 0 < A) (hr : 0 < r) (hB : 0 ≤ B)
    (hw : ∀ y, 0 ≤ w y) (hp : ∀ y, 0 ≤ p y)
    (hv : Integrable (fun y => w y * p y) μ)
    (hd : MeasurableSet bad) (hbad : μ.real bad ≤ r^4/4)
    (hf : ∀ y ∉ bad, A * r^4 ≤ p y)
    (he : MeasurableSet event) (hvol : μ.real event ≤ V)
    (ht : ∀ x ∈ event, LocalTest μ w x r)
    (hi : IntegrableOn src event μ) (hs : ∀ x ∈ event, src x ≤ B * w x) :
    (∫ x in event, src x ∂μ) ≤
      (V * B * (2 / (A * Real.exp (-1) * r^8))) * ∫ y, w y * p y ∂μ := by
  let Z := ∫ y, w y * p y ∂μ
  let c := 2 / (A * Real.exp (-1) * r^8)
  have hz : 0 ≤ Z := integral_nonneg fun y => mul_nonneg (hw y) (hp y)
  have hc : 0 ≤ c := by unfold c; positivity
  have hpoint (x) (hx : x ∈ event) : src x ≤ B * (c * Z) := by
    refine (hs x hx).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact density_cap bad w p A r hA hr hw hp hv hd hbad hf x (ht x hx)
  calc
    _ ≤ ∫ _ in event, B * (c * Z) ∂μ :=
      setIntegral_mono_on hi (integrable_const _) he hpoint
    _ = μ.real event * (B * (c * Z)) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ V * (B * (c * Z)) := mul_le_mul_of_nonneg_right hvol (by positivity)
    _ = V * B * c * Z := by ring

end RoughHarmonic

#print axioms RoughHarmonic.tested_pair
#print axioms RoughHarmonic.density_cap
#print axioms RoughHarmonic.marked_bound
