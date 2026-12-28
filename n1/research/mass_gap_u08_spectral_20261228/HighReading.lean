import XuGap.ContactVariation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A normalized high-height estimate for two original rows

The moving lower endpoint may meet an eigenvalue. The probability
on the right is that of the same flag in the unmodified vacuum law.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

def highVariation (x : SourceRow r) (y : Test r.slots) (d : ℝ) (U : r.gaugeConfig) :=
  ∑ s ∈ highSlice (heights r U) d, ‖readingAt r centeredSource x [y] U s‖

variable {x : SourceRow r} {d L : ℝ}

theorem high_nonneg (x : SourceRow r) (y : Test r.slots) (d : ℝ) (U : r.gaugeConfig) :
    0 ≤ highVariation r x y d U := sum_nonneg fun _ _ => norm_nonneg _

theorem high_measurable (hx : Measurable x) (y : Test r.slots) (d : ℝ) :
    Measurable (highVariation r x y d) := by
  unfold highVariation highSlice
  simp only [sum_filter]
  apply measurable_height_sum
  intro s hs
  exact Measurable.ite (measurableSet_le measurable_const (Real.continuous_sqrt.measurable.comp hs))
    (reading_measurable r (centered_source_reading r) hx _ hs).norm measurable_const

theorem high_price (hd : 0 < d) (b : HasRowBound r x L) (y : Test r.slots)
    (U : r.gaugeConfig) :
    highVariation r x y d U ≤ (L * rowLength y / d) * normalizedWeight r U := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [highVariation,off_heights r h,highSlice,filter_empty,sum_empty]
    exact mul_nonneg (div_nonneg (mul_nonneg b.1 (rowLength_nn _)) hd.le)
      (normalized_nonneg r U)
  have p := sharp_profile (heights r U) hd
  calc
    _ = (∑ s ∈ highSlice (heights r U) d, ‖lineAt U s (x U) y‖) * normalizedWeight r U := by
      rw [highVariation,Finset.sum_mul]
      refine sum_congr rfl fun s hs => ?_
      rw [positive_reading r x y U (p.positive s hs),norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (normalized_nonneg r U)]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sharp_line h _ hd _ _).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (b.2 U h) (rowLength_nn _)) hd.le))
        (normalized_nonneg r U)

theorem high_integrated (hd : 0 < d) (hx : Measurable x) (b : HasRowBound r x L)
    (y : Test r.slots) (S : Set r.gaugeConfig) :
    IntegrableOn (highVariation r x y d) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, highVariation r x y d U ∂linkMeasure r.geometry.n) ≤
      L * rowLength y / d * pairIntegral r S [] := by
  have p := pair_integrable r [] S
  rw [pair_empty] at p
  have t := dominated_budget (high_measurable r hx y d) (high_nonneg r x y d)
    (Integrable.const_mul p _) (high_price r hd b y)
  rw [pairIntegral,pair_empty]
  rwa [integral_const_mul] at t

theorem global_high (hd : 0 < d) (hx : Measurable x) (b : HasRowBound r x L)
    (y : Test r.slots) :
    (∫ U, highVariation r x y d U ∂linkMeasure r.geometry.n) ≤ L * rowLength y / d := by
  have t := (high_integrated r hd hx b y Set.univ).2
  rwa [Measure.restrict_univ,pair_normalized,mul_one] at t

#print axioms XuGap.OriginalMeasure.Occupied.high_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.high_measurable
#print axioms XuGap.OriginalMeasure.Occupied.high_price
#print axioms XuGap.OriginalMeasure.Occupied.high_integrated
#print axioms XuGap.OriginalMeasure.Occupied.global_high

end XuGap.OriginalMeasure.Occupied
