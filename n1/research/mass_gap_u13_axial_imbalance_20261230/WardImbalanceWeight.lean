import XuGap.WardImbalancePair
import XuGap.WardGramPfaffian
import XuGap.VacuumSign
import XuGap.PhysicalCongruence

/-!
# The undivided ordered Majorana polynomial
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

variable {n : ℕ} [NeZero n]

attribute [local instance] slot_nonzero

def value (U : Config n) (a b t : ℂ) :=
  pfaffianOrdered (slotCount n) (orderedMatrix (current U a b t))

def weight (U : Config n) (a b : ℂ) := value U a b 1

variable (U : Config n) {β : ℝ} (hu : gaugeDensity β U ≠ 0)

include hu

theorem value_square (a b t : ℂ) :
    value U a b t ^ 2 = (current U a b t).det := by
  have hs : Skew (orderedMatrix (current U a b t)) := by
    intro i j
    exact congrFun (congrFun (current_skew a b hu t) ((slotOrder n).symm i)) ((slotOrder n).symm j)
  rw [value,XuGap.WardGram.pfaffian_square _ (slot_even _) hs,order_det]

theorem vacuum_square (m : ℝ) : vacuum U m ^ 2 = (majoranaMatrix U m).det := by
  rw [vacuum,XuGap.WardGram.pfaffian_square _ (slot_even _) (skew_majorana _ _ _ hu),order_det]

theorem weight_square (a b : ℂ) :
    weight U a b ^ 2 = (charge (n := n)).det * (pencil U a b).det := by
  rw [weight,value_square U hu,letter_det,Matrix.det_mul]

#print axioms XuGap.WardImbalance.value
#print axioms XuGap.WardImbalance.weight
#print axioms XuGap.WardImbalance.value_square
#print axioms XuGap.WardImbalance.vacuum_square
#print axioms XuGap.WardImbalance.weight_square

end XuGap.WardImbalance
