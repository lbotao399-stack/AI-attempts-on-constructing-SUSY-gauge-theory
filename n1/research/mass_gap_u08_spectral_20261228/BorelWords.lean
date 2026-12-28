import XuGap.BorelSweep
import XuGap.PolynomialReading

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Measurable marked moments in the original normalized law

The argument works for both raw and centered words. It uses only
fixed-coefficient readings and the full spectral projection.
-/

variable (r : XuGap.ActualU1FiniteRegulator)

def readingAt (W : Family r) (x : SourceRow r) (l : List (Test r.slots))
    (U : r.gaugeConfig) (s : ℝ) : ℂ :=
  weighted r W U (letters ((x U ᵥ* atom U s) :: l))

theorem reading_off {U : r.gaugeConfig} (h : gaugeDensity r.beta U = 0)
    (W : Family r) (l : List (Test r.slots)) :
    weighted r W U (letters l) = 0 := by
  rw [weighted_apply,scalarWeight,h,Complex.ofReal_zero,zero_div,zero_mul]

theorem reading_representative (W : Family r) (x : SourceRow r)
    (l : List (Test r.slots)) (U : r.gaugeConfig) (s : ℝ) :
    readingAt r W x l U s = weighted r W U (letters ((x U ᵥ* bAtom r U s) :: l)) := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [readingAt,reading_off r h,reading_off r h]
  · rw [bAtom_eq r h,readingAt]

theorem measurable_projected_row {s : r.gaugeConfig → ℝ} (hs : Measurable s)
    {x : SourceRow r} (hx : Measurable x) (i : r.slots) :
    Measurable (fun U => (x U ᵥ* bAtom r U (s U)) i) := by
  change Measurable (fun U => ∑ j : r.slots, x U j * bAtom r U (s U) j i)
  exact Finset.measurable_sum univ (fun j _ =>
    (measurable_pi_iff.mp hx j).mul (bAtom_entry r hs j i))

theorem reading_measurable {W : Family r} (hW : FiniteReading r (weighted r W))
    {x : SourceRow r} (hx : Measurable x) (l : List (Test r.slots))
    {s : r.gaugeConfig → ℝ} (hs : Measurable s) :
    Measurable (fun U => readingAt r W x l U (s U)) := by
  simp only [reading_representative,first_read,dotProduct]
  apply Finset.measurable_sum
  intro i _
  exact (measurable_projected_row r hs hx i).mul
    (hW.fixed (letters (unitRow i :: l))).continuous.measurable

theorem reading_norm (W : Family r) (x : SourceRow r) (l : List (Test r.slots))
    (U : r.gaugeConfig) (s : ℝ) :
    ‖readingAt r W x l U s‖ =
      sourceFactor r U * ‖W U (letters ((x U ᵥ* atom U s) :: l))‖ := by
  rw [readingAt,weighted_apply,norm_mul,sourceFactor_norm]

theorem reading_sum {U : r.gaugeConfig} (ha : gaugeDensity r.beta U ≠ 0)
    (W : Family r) (x : SourceRow r) (l : List (Test r.slots)) :
    ∑ s ∈ heights r U, readingAt r W x l U s = weighted r W U (letters (x U :: l)) :=
  first_resolve (heights_resolve r ha) (weighted r W U) (x U) l

#print axioms XuGap.OriginalMeasure.Occupied.reading_off
#print axioms XuGap.OriginalMeasure.Occupied.reading_representative
#print axioms XuGap.OriginalMeasure.Occupied.measurable_projected_row
#print axioms XuGap.OriginalMeasure.Occupied.reading_measurable
#print axioms XuGap.OriginalMeasure.Occupied.reading_norm
#print axioms XuGap.OriginalMeasure.Occupied.reading_sum

end XuGap.OriginalMeasure.Occupied
