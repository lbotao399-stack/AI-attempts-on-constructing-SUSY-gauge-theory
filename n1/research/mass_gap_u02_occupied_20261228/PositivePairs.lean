import XuGap.CenteredSquare
import XuGap.PairAgreement
import XuGap.PackedNormalization
import XuGap.PairedTotal

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Positive paired coefficients and the squared-word identity

All quantities are at the same fixed links. There is no rank test
and the argument never divides by the empty source coefficient.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

theorem charge_sum (U : Config n) (e : Even n) :
    pairingTotal (pairedValue U) (chargeBasis n) = 1 := by
  have h := fill_total (chargeBasis n) (original U)
  rw [normalized_fill U e,Complex.one_re] at h
  exact h.symm

theorem empty_paired (U : Config n) :
    pairedValue U [] = (vacuum U masslessTuning).re := by
  change (original U 1).re = _
  rw [original_empty]

variable (e : Even n) (ha : gaugeDensity β U ≠ 0)
include e ha

theorem paired_same_sign (a b : List (Line n)) :
    0 ≤ pairedValue U a * pairedValue U b :=
  (value_rules U).compare (fun l => actual_diagonal e ha l []) a b

theorem paired_nonnegative (l : List (Line n)) : 0 ≤ pairedValue U l :=
  total_compare _ _ (charge_sum U e) (paired_same_sign e ha) l

theorem square (l : List (Line n)) :
    (∀ a : List (Line n), 0 ≤ pairedValue U a) ∧
    (∀ a : List (Line n), (pairedValue U a : ℂ) = original U (pairedBra a)) ∧
    pairingTotal (pairedValue U) (chargeBasis n) = 1 ∧
    squares (original U) l 1 = assign l (fun a b => pairedValue U a * pairedValue U b) :=
  ⟨paired_nonnegative e ha,value_cast e ha,charge_sum U e,centered_square e ha l⟩

#print axioms XuGap.OriginalMeasure.Occupied.charge_sum
#print axioms XuGap.OriginalMeasure.Occupied.empty_paired
#print axioms XuGap.OriginalMeasure.Occupied.paired_same_sign
#print axioms XuGap.OriginalMeasure.Occupied.paired_nonnegative
#print axioms XuGap.OriginalMeasure.Occupied.square

end XuGap.OriginalMeasure.Occupied
