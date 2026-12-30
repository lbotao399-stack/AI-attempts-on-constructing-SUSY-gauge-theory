import XuGap.WardGramEndpoint
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Original normalization
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β m : ℝ) (p : ℕ)

theorem same_vacuum (e : Even n) (hm : 0 ≤ m) (hp : 0 < p) :
    (comparison β m p 0 n : ℂ) = denominator (n := n) β m := by
  rw [comparison,← integral_complex_ofReal, denominator]
  simp only [zero_cast β _ m e hm hp]

#print axioms XuGap.WardGram.same_vacuum

end XuGap.WardGram
