import JetDecay
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier coefficients with a retained measurable variable

Only the values of the test, at each fixed spatial coordinate, must be
measurable in the retained variable. No derivative in that variable occurs.
-/
noncomputable section
open UnitAddTorus MeasureTheory
namespace E07.Review

variable {p : ℕ} {W : Type*} [MeasurableSpace W]

theorem borel_coefficient (J : W → Jet p)
    (h : ∀ x, Measurable (fun w => J w [] x)) (v : Fin p → ℤ) :
    Measurable (fun w => mFourierCoeff (J w []) v) := by
  let u (x : UnitAddTorus (Fin p)) (w : W) := mFourier (-v) x • J w [] x
  have a : Measurable (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun w => (mFourier (-v)).continuous.smul (J w []).continuous)
      (fun x => measurable_const.smul (h x))
  simp_rw [coefficient_integral]
  exact (a.stronglyMeasurable.integral_prod_left
    (μ := (volume : Measure (UnitAddTorus (Fin p))))).measurable

#print axioms E07.Review.borel_coefficient
end E07.Review
