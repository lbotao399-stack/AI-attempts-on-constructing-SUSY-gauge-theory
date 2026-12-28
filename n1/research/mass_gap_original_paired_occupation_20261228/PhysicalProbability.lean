import XuGap.CompleteLines
import XuGap.FrameProbability

/-!
# Positive normalized assignments in the original ordered frame

The assignment sum is one at fixed active links. In the weighted
convention it is the original gauge factor on *all* links.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

def physicalAssignments (n : ℕ) := (originalPairFrame n).sublists'

def weightedOccupation (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (l : List (PairLabel r.geometry.n)) : ℂ :=
  pairCoeff l * originalCorrected r U (pairRows l).rows

theorem actualU1_occupation (hu : originalActive r U) :
    (∀ a, 0 ≤ occupation (r.actualD U) 0 a) ∧
    ((physicalAssignments r.geometry.n).map (occupation (r.actualD U) 0)).sum = 1 :=
  occupation_probability hu _ (originalPairFrame_gram r.geometry.n)

theorem actualU1_weighted_occupation (r : ActualU1FiniteRegulator) (U : r.gaugeConfig) :
    (∀ a, 0 ≤ weightedOccupation r U a) ∧
    ((physicalAssignments r.geometry.n).map (weightedOccupation r U)).sum =
      (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) := by
  refine ⟨fun a => (pairRows_complete a).original U,?_⟩
  have h : weightedOccupation r U = fun a =>
      (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) *
        occupation (r.actualD U) 0 a := funext (occupation_weighted r U)
  rw [h,List.sum_map_mul_left]
  by_cases hu : originalActive r U
  · rw [(actualU1_occupation hu).2,mul_one]
  unfold originalActive at hu
  rw [not_ne_iff.mp hu,Complex.ofReal_zero,zero_mul]

end XuGap

#print axioms XuGap.actualU1_occupation
#print axioms XuGap.actualU1_weighted_occupation
