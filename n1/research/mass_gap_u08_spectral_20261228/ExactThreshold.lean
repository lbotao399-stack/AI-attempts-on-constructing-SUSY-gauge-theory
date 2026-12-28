import XuGap.HighReading
import XuGap.FullResponse

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Height δ, squared height δ² and the exact kernel contribution

The high set is closed at its lower endpoint. The complementary
positive slice excludes the kernel and uses a strict upper cutoff.
-/

variable (r : XuGap.ActualU1FiniteRegulator) {δ : ℝ}

theorem punctured_square (U : r.gaugeConfig) (h : 0 < δ) :
    lowSlice (positiveHeights r U) δ = belowSet (heights r U) (δ^2) := by
  ext s
  rw [lowSlice,belowSet,mem_filter,mem_filter,mem_positive,Real.sqrt_lt' h,and_assoc]

theorem high_positive (U : r.gaugeConfig) (h : 0 < δ) :
    highSlice (positiveHeights r U) δ = highSlice (heights r U) δ := by
  ext s
  rw [highSlice,highSlice,mem_filter,mem_filter,mem_positive]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,Real.sqrt_pos.mp (h.trans_le a.2)⟩,a.2⟩⟩

theorem three_heights {M : Type} [AddCommMonoid M] (U : r.gaugeConfig) (h : 0 < δ)
    (F : ℝ → M) (p : (0:ℝ) ∉ heights r U → F 0 = 0) :
    ∑ s ∈ heights r U, F s = F 0 + ∑ s ∈ belowSet (heights r U) (δ^2), F s +
      ∑ s ∈ highSlice (heights r U) δ, F s := by
  rw [total_with_origin,← cut_complement (positiveHeights r U) δ F,
    punctured_square r U h,high_positive r U h,add_assoc (F 0),add_comm (F 0)]
  split
  · rfl
  · next a => rw [p a]

theorem reading_outside {U : r.gaugeConfig} {s : ℝ} (h : s ∉ heights r U)
    (W : Family r) (x : SourceRow r) (l : List (Test r.slots)) :
    readingAt r W x l U s = 0 := by
  by_cases d : gaugeDensity r.beta U = 0
  · rw [readingAt,reading_off r d]
  rw [readingAt,outside_resolution d (heights_resolve r d) h,Matrix.vecMul_zero,first_read,
    zero_dotProduct]

theorem original_three_parts (U : r.gaugeConfig) (h : 0 < δ)
    (W : Family r) (x : SourceRow r) (l : List (Test r.slots)) :
    weighted r W U (letters (x U :: l)) =
      readingAt r W x l U 0 + ∑ s ∈ belowSet (heights r U) (δ^2), readingAt r W x l U s +
        ∑ s ∈ highSlice (heights r U) δ, readingAt r W x l U s := by
  refine Eq.trans ?_ (three_heights r U h (readingAt r W x l U)
    (fun d => reading_outside r d W x l))
  by_cases d : gaugeDensity r.beta U = 0
  · rw [reading_off r d,off_heights r d,sum_empty]
  exact (reading_sum r d W x l).symm

theorem centered_three_prices (U : r.gaugeConfig) (h : 0 < δ)
    (x : SourceRow r) (y : Test r.slots) :
    variation r centeredSource x [y] U = ‖readingAt r centeredSource x [y] U 0‖ +
      smallVariation r centeredSource x [y] (δ^2) U + highVariation r x y δ U :=
  three_heights r U h (fun s => ‖readingAt r centeredSource x [y] U s‖)
    (fun d => (congrArg norm (reading_outside r d centeredSource x [y])).trans norm_zero)

#print axioms XuGap.OriginalMeasure.Occupied.punctured_square
#print axioms XuGap.OriginalMeasure.Occupied.high_positive
#print axioms XuGap.OriginalMeasure.Occupied.three_heights
#print axioms XuGap.OriginalMeasure.Occupied.reading_outside
#print axioms XuGap.OriginalMeasure.Occupied.original_three_parts
#print axioms XuGap.OriginalMeasure.Occupied.centered_three_prices

end XuGap.OriginalMeasure.Occupied
