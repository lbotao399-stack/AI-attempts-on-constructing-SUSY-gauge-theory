import OddVacuum.ChoosePair
import OddVacuum.Average

/-! An ordered fixed word at the original vacuum detects a nonzero odd moment. Its slots are selected after the functional is fixed and before exposing the gauge configuration. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
namespace OddVacuum

open LatticeDag.Exchange LatticeDag.Compact

variable (r : ActualU1FiniteRegulator) {j : ℕ}

def testWord (xs : List (Slot r.geometry.n)) : Insertion r.geometry.n :=
  fun _ => mon (pairs xs)

theorem raw_reading (xs : List (Slot r.geometry.n)) (o : Odd xs.length) :
    bad r (testWord r xs) = OrderedIndex.average r (testWord r xs) := by
  have h := twice_bad r (good_const (mon (pairs xs)))
  have e : rotated (testWord r xs) = (-1:ℂ) • testWord r xs := by
    funext U
    change twist _ Complex.I (mon (pairs xs)) = (-1:ℂ) • mon (pairs xs)
    rw [twist_pairs, o.neg_one_pow]
  change 2 * bad r (testWord r xs) = OrderedIndex.average r (testWord r xs) -
    OrderedIndex.average r (rotated (testWord r xs)) at h
  rw [e,average_smul] at h
  linear_combination h/2

theorem literal (o : Odd j) :
    ∃ xs : List (Slot r.geometry.n), xs.length = j ∧
      bad r (testWord r xs) = OrderedIndex.average r (testWord r xs) ∧
      ‖globalMoment r.geometry.n r.beta j‖ ≤ (6*(r.geometry.n:ℝ)^4)^j *
        ‖bad r (testWord r xs)‖ := by
  obtain ⟨xs,l,h⟩ := choose_list ((SeaDisk.reading r.geometry.n r.beta).comp order) j
  have a := raw_reading r xs (l.symm ▸ o)
  exact ⟨xs,l,a, by rw [a]; exact h⟩

end OddVacuum

#print axioms OddVacuum.raw_reading
#print axioms OddVacuum.literal
