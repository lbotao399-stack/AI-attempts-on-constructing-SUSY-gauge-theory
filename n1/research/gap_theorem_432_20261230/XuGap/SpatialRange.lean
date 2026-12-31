import Mathlib

/-!
# Xu C.2. A kernel supported in a fixed spatial neighborhood

The two marginal integrals are equal by exchange of variables.
The measure is ordinary spatial volume.
-/

noncomputable section

open MeasureTheory Real Filter

open scoped InnerProductSpace SchwartzMap FourierTransform

namespace XuGap

abbrev Spatial := EuclideanSpace ℝ (Fin 3)

def rangeStrip (R : ℝ) (f : Spatial → ℂ) (z : Spatial × Spatial) : ℝ :=
  (Metric.closedBall (0 : Spatial) R).indicator (fun _ => ‖f z.1‖^2) (z.2 - z.1)

theorem rangeStrip_nonneg (R : ℝ) (f : Spatial → ℂ) (z : Spatial × Spatial) :
    0 ≤ rangeStrip R f z :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem rangeStrip_slice (R : ℝ) (f : Spatial → ℂ) (x : Spatial) :
    Integrable (fun y => rangeStrip R f (x,y)) ∧
    (∫ y, rangeStrip R f (x,y)) = volume.real (Metric.closedBall (0 : Spatial) R) * ‖f x‖^2 := by
  let D := Metric.closedBall (0 : Spatial) R
  have hD : MeasurableSet D := measurableSet_closedBall
  let u := D.indicator (fun _ => ‖f x‖^2)
  have hi : Integrable u := (integrable_indicator_iff hD).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)
  constructor
  · exact ((measurePreserving_sub_right volume x).integrable_comp hi.aestronglyMeasurable).mpr hi
  · change (∫ y, u (y-x)) = _
    rw [integral_sub_right_eq_self, show (∫ y, u y) = _ from
      integral_indicator_const (μ := volume) (‖f x‖^2) hD]
    rfl

theorem rangeStrip_integral (R : ℝ) {f : Spatial → ℂ} (hc : Continuous f)
    (hf : Integrable (fun x => ‖f x‖^2)) :
    Integrable (rangeStrip R f) (volume.prod volume) ∧
    (∫ z, rangeStrip R f z ∂volume.prod volume) =
      volume.real (Metric.closedBall (0 : Spatial) R) * ∫ x, ‖f x‖^2 := by
  let D := Metric.closedBall (0 : Spatial) R
  have hm : Measurable (rangeStrip R f) := by
    have hD : MeasurableSet {z : Spatial × Spatial | z.2 - z.1 ∈ D} :=
      (measurable_snd.sub measurable_fst) measurableSet_closedBall
    exact ((hc.measurable.comp measurable_fst).norm.pow_const 2).indicator hD
  have hi : Integrable (rangeStrip R f) (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun x => (rangeStrip_slice R f x).1,?_⟩
    simp_rw [Real.norm_of_nonneg (rangeStrip_nonneg _ _ _), (rangeStrip_slice R f _).2]
    exact hf.const_mul _
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp_rw [(rangeStrip_slice R f _).2, integral_const_mul]

theorem finite_range_bound (R C : ℝ) (hC : 0 ≤ C)
    {f : Spatial → ℂ} (hc : Continuous f) (hf : Integrable (fun x => ‖f x‖^2))
    {T : Spatial × Spatial → ℂ} (ht : ∀ x y, R < ‖y-x‖ → T (x,y) = 0)
    (hb : ∀ x y, ‖T (x,y)‖ ≤ C * (‖f x‖ * ‖f y‖)) :
    ‖∫ z, T z ∂volume.prod volume‖ ≤
      C * (volume.real (Metric.closedBall (0 : Spatial) R) * ∫ x, ‖f x‖^2) := by
  obtain ⟨hi,he⟩ := rangeStrip_integral R hc hf
  have hs := (hi.add hi.swap).const_mul (C/2)
  have heq : (∫ z, (C/2) * (rangeStrip R f z + rangeStrip R f z.swap) ∂volume.prod volume)
      = C * (volume.real (Metric.closedBall (0 : Spatial) R) * ∫ x, ‖f x‖^2) := by
    have hj : Integrable (fun z : Spatial × Spatial => rangeStrip R f z.swap) (volume.prod volume) := hi.swap
    rw [integral_const_mul, integral_add hi hj, integral_prod_swap, he]
    ring
  rw [← heq]
  refine norm_integral_le_of_norm_le hs (Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  change ‖T (x,y)‖ ≤ C/2 * (rangeStrip R f (x,y) + rangeStrip R f (y,x))
  rcases le_or_gt ‖y-x‖ R with h|h
  · have hk : y-x ∈ Metric.closedBall (0 : Spatial) R := by simpa using h
    have hj : x-y ∈ Metric.closedBall (0 : Spatial) R := by simpa [norm_sub_rev x y] using h
    simp only [rangeStrip, Set.indicator_of_mem hk, Set.indicator_of_mem hj]
    refine (hb x y).trans ?_
    nlinarith [mul_nonneg hC (sq_nonneg (‖f x‖-‖f y‖))]
  · rw [ht x y h, norm_zero]
    exact mul_nonneg (by positivity) (add_nonneg
      (rangeStrip_nonneg _ _ _) (rangeStrip_nonneg _ _ _))

end XuGap
