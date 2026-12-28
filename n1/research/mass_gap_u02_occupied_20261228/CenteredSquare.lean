import XuGap.DiagonalPairs
import XuGap.SplitSquares
import XuGap.WholePairs

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The squared singleton sum is the paired convolution

Both functions use the original configuration throughout. The list
recursions sum over independent decisions at each occurrence.
-/

variable {n : ℕ} [NeZero n]

theorem value_rules (U : Config n) : PairRules (pairedValue U) where
  perm := value_perm U
  twice := value_twice U

variable {β : ℝ} {U : Config n} (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem paired_convolution (l a b : List (Line n)) :
    allPaired l (double (original U)) (pairedBra a) (pairedBra b) =
      (convPairs (pairedValue U) l a b : ℂ) := by
  induction l generalizing a b with
  | nil =>
    change original U (pairedBra a) * original U (pairedBra b) =
      ((pairedValue U a * pairedValue U b : ℝ) : ℂ)
    rw [Complex.ofReal_mul,value_cast e ha,value_cast e ha]
  | cons x l ih =>
    rw [allPaired_cons,paired_eval,← pairedBra_cons,← pairedBra_cons,ih,ih,
      (value_rules U).split,Complex.ofReal_add]

theorem centered_square (l : List (Line n)) :
    squares (original U) l 1 = assign l (fun a b => pairedValue U a * pairedValue U b) := by
  have t : moment U (l.map pairedWord).prod =
      (convPairs (pairedValue U) l [] [] : ℂ) := paired_convolution e ha l [] []
  rw [paired_squares e ha] at t
  simpa only [convPairs,List.append_nil] using Complex.ofReal_injective t

theorem actual_diagonal (l a : List (Line n)) :
    0 ≤ convPairs (pairedValue U) l a a := by
  apply (value_rules U).diagonal
  intro r
  simpa only [convPairs,List.append_nil,← centered_square e ha] using
    squares_nonneg (original U) r 1

#print axioms XuGap.OriginalMeasure.Occupied.value_rules
#print axioms XuGap.OriginalMeasure.Occupied.paired_convolution
#print axioms XuGap.OriginalMeasure.Occupied.centered_square
#print axioms XuGap.OriginalMeasure.Occupied.actual_diagonal

end XuGap.OriginalMeasure.Occupied
