import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Cauchy for two nonnegative readings on one measure

The measure need not be a probability. In particular it may be the
restriction to an event on a common space of link histories.
-/

noncomputable section
open MeasureTheory
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (sf : ∀ w, 0 ≤ f w) (sg : ∀ w, 0 ≤ g w)
include hf hg sf sg

theorem root_integrable : Integrable (fun w => √(f w * g w)) μ := by
  apply (hf.add hg).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
    (hf.1.mul hg.1))
  apply Filter.Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Pi.add_apply,Pi.mul_apply]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (sf _) (sg _),
    by nlinarith only [sq_nonneg (f w),sq_nonneg (g w),mul_nonneg (sf w) (sg w)]⟩

theorem two_readings :
    (∫ w, √(f w * g w) ∂μ) ≤ √((∫ w, f w ∂μ) * (∫ w, g w ∂μ)) := by
  let a := ∫ w, f w ∂μ
  let b := ∫ w, √(f w * g w) ∂μ
  let c := ∫ w, g w ∂μ
  have hb := root_integrable hf hg sf sg
  have h : ∀ t : ℝ, 0 ≤ a * (t * t) + (2*b) * t + c := by
    intro t
    have h₁ := hf.mul_const (t*t)
    have h₂ := hb.mul_const (2*t)
    have p := integral_nonneg (μ := μ) (f :=
      fun w => f w * (t*t) + √(f w*g w) * (2*t) + g w) (fun w => by
        change 0 ≤ f w * (t*t) + √(f w*g w) * (2*t) + g w
        have q := sq_nonneg (√(f w) * t + √(g w))
        rw [Real.sqrt_mul (sf _)]
        nlinarith only [q,congrArg (· * t^2) (Real.sq_sqrt (sf w)),Real.sq_sqrt (sg w)])
    change 0 ≤ ∫ w, (f w * (t*t) + √(f w * g w) * (2*t)) + g w ∂μ at p
    have hp : Integrable (fun w => f w * (t*t) + √(f w * g w) * (2*t)) μ := h₁.add h₂
    rw [integral_add hp hg,integral_add h₁ h₂,integral_mul_const,
      integral_mul_const] at p
    change 0 ≤ a * (t*t) + b * (2*t) + c at p
    nlinarith only [p]
  have d := discrim_le_zero h
  rw [discrim] at d
  change b ≤ √(a*c)
  exact Real.le_sqrt_of_sq_le (by nlinarith only [d])

#print axioms XuGap.OriginalMeasure.Occupied.Mass.root_integrable
#print axioms XuGap.OriginalMeasure.Occupied.Mass.two_readings

end XuGap.OriginalMeasure.Occupied.Mass
