import XuGap.WardImbalanceOriginal

/-!
# The full complex imbalance partition uses one original denominator
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def complexAt (a b : ℂ) :=
  ∫ U : r.gaugeConfig, (gaugeDensity r.beta U:ℂ) * weight U a b ∂linkMeasure r.geometry.n

def characteristic (z : ℂ) :=
  complexAt r (m*Complex.exp z) (m*Complex.exp (-z)) /
    denominator (n := r.geometry.n) r.beta m

variable (hm : 0 < m)
include hm

theorem diagonal_complex : complexAt r m m = denominator (n := r.geometry.n) r.beta m := by
  rw [complexAt,denominator]
  apply integral_congr_ae
  filter_upwards with U
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [hu]
  rw [weight_diagonal U m r.geometry.even hu hm]

theorem characteristic_eq (z : ℂ) :
    characteristic r m z =
      ∫ U, Complex.exp (z * (indexValue r U:ℂ)/2) ∂law r m := by
  rw [characteristic,complexAt,law,marginal r.beta m r.geometry.even hm]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [hu]
  rw [tilt r U hu m hm]
  ring

theorem real_characteristic (t : ℝ) :
    characteristic r m t = (response r m t:ℂ) := by
  rw [characteristic_eq r m hm,response_eq r m hm,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  push_cast
  rfl

#print axioms XuGap.WardImbalance.complexAt
#print axioms XuGap.WardImbalance.characteristic
#print axioms XuGap.WardImbalance.diagonal_complex
#print axioms XuGap.WardImbalance.characteristic_eq
#print axioms XuGap.WardImbalance.real_characteristic

end XuGap.WardImbalance
