import XuGap.PairExpansion
import XuGap.PencilCalibration

/-!
# Occupation probabilities at fixed active links
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem occupation_sign (hu : originalActive r U) (l : List (PairLabel r.geometry.n)) :
    0 ≤ occupation (r.actualD U) 0 l :=
  (pairRows_complete l).nonnegative hu 0 (pairShape_zero _) realCone_zero

theorem occupation_probability (hu : originalActive r U)
    (l : List (PairLabel r.geometry.n)) (h : (l.map PairLabel.gram).sum = 1) :
    (∀ a, 0 ≤ occupation (r.actualD U) 0 a) ∧
    (l.sublists'.map (occupation (r.actualD U) 0)).sum = 1 := by
  refine ⟨occupation_sign hu,?_⟩
  rw [← occupation_expansion,h,zero_add,gaugedPair_full r (original_pairShape hu)]

theorem occupation_weighted (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (l : List (PairLabel r.geometry.n)) :
    pairCoeff l * originalCorrected r U (pairRows l).rows =
      (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) * occupation (r.actualD U) 0 l := by
  rw [occupation,originalCorrected,originalJoint,pairedIntegral,pairPencil_zero,mul_left_comm]
  rfl

end XuGap

#print axioms XuGap.occupation_sign
#print axioms XuGap.occupation_probability
#print axioms XuGap.occupation_weighted
