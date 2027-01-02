import YM.CF.Reflect.Paint

/-! # Integrated reflection positivity with matched odd channels

Both halves carry the same finite measure. The order of the insertion,
the exponential with crossings, and the final exponential is fixed.
-/
namespace Paper.Reflection
noncomputable section
open YM.CF YM.CF.Fock YM.CF.Reflect NormedSpace MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BoundedContinuousFunction ComplexOrder
attribute [local instance] opCStarAlgebra

variable {D n : Type*} [TopologicalSpace D] [LinearOrder n] [Fintype n]
variable (V : UNI n) {S : Finset n} {b : Bool} {F L R : CBox D n}

theorem cloud_transfer_apply (b : Bool) (F L R : CBox D n) (C : CSeat D n) (z : D × D) :
    (tile V b F * exp (opposite V L + direct L + C) * exp (opposite V R + direct R)) z =
      (chord b • (theta V (F z.2) * F z.1)) * exp (theta V (L z.2) + L z.1 + C z) *
        exp (theta V (R z.2) + R z.1) := by
  rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply,
    YM.CF.Reflect.eval_exp, YM.CF.Reflect.eval_exp]
  rfl

variable [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]

theorem cloud_transfer_nonneg (v : Finset n) (p : twist V (cutM vᶜ) = cutM v)
    (q : twist V (cutM S) = cutM Sᶜ) (μ : Measure D) [IsFiniteMeasure μ]
    (hF : Hut S b F) (hL : Hut S false L) (hR : Hut S false R)
    {C : CSeat D n} (hC : Faced V S C) :
    0 ≤ YM.CF.Reflect.factor μ v
      (tile V b F * exp (opposite V L + direct L + C) * exp (opposite V R + direct R)) := by
  rcases isEmpty_or_nonempty D with h | h
  · letI : IsEmpty D := h
    unfold YM.CF.Reflect.factor
    simp only [Measure.eq_zero_of_isEmpty (μ.prod μ), integral_zero_measure, le_refl]
  · letI : Nonempty D := h
    have hl := attendsCone L C hL hC q
    have hr := attendsCone R 0 hR Faced.zero q
    rw [add_zero] at hr
    exact cloud_pos V v p q μ (rain_mul (rain_mul (Faced.square b F hF).run hl q) hr q)

/-- Each odd channel uses the same function in both arguments, with the
reflection phase and operator order inherited from the Fock algebra. -/
theorem cloud_transfer_tiles_nonneg (v : Finset n) (p : twist V (cutM vᶜ) = cutM v)
    (q : twist V (cutM S) = cutM Sᶜ) (μ : Measure D) [IsFiniteMeasure μ]
    (hF : Hut S b F) (hL : Hut S false L) (hR : Hut S false R)
    {ι : Type*} (s : Finset ι) (T : ι → CBox D n) (hT : ∀ i ∈ s, Hut S true (T i)) :
    0 ≤ ∫ z : D × D,
      ((chord b • (theta V (F z.2) * F z.1)) *
        exp (theta V (L z.2) + L z.1 +
          ∑ i ∈ s, chord true • (theta V (T i z.2) * T i z.1)) *
        exp (theta V (R z.2) + R z.1)) v v ∂μ.prod μ := by
  have hC : Faced V S (∑ i ∈ s, tile V true (T i)) :=
    Faced.sumX s _ (fun i hi => Faced.square true (T i) (hT i hi))
  have h := cloud_transfer_nonneg V v p q μ hF hL hR hC
  unfold YM.CF.Reflect.factor at h
  simpa only [cloud_transfer_apply, BoundedContinuousFunction.sum_apply, brick] using h

end
end Paper.Reflection
