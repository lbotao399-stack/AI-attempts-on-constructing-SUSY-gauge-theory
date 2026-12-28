import XuGap.AssignmentPhase
import XuGap.CenteredChoice

/-!
# Square, at a fixed actual gauge configuration

The two sides use ordered choices with multiplicity. The
quaternionic pairing is taken in the physical U01 basis.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}

theorem actualU1_square (hu : originalActive r U) (l : List (PairLabel r.geometry.n)) :
    ((slotChoices rowChoice l).map fun b =>
        (Complex.normSq (amplitude (r.actualD U) b) : ℂ)).sum =
    ((divisions l).map fun d =>
        occupation (r.actualD U) 0 d.1 * occupation (r.actualD U) 0 d.2).sum := by
  have h := original_pairShape hu
  have hz := pairShape_zero r.geometry.n
  have he := quaternion_square_joint (o := slotOrder r.geometry.n) (slotCount_pos _)
    (h.skew hz) (jointJ_bar _) (originalJ_orthogonal _) (originalJ_det _) (h.real hz)
    physicalProbe physicalProbe_first physicalProbe_second l
  rw [centered_choices,List.map_map] at he
  exact he.trans (congrArg List.sum (List.map_congr_left (fun d _ => diagonal_physical hu d)))

theorem actualU1_weighted_square (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (l : List (PairLabel r.geometry.n)) :
    ((slotChoices rowChoice l).map fun b =>
        (Complex.normSq (originalCorrected r U (singleRows b).rows) : ℂ)).sum =
    ((divisions l).map fun d =>
        weightedOccupation r U d.1 * weightedOccupation r U d.2).sum := by
  let w : ℂ := ActualFiniteSU2OverlapU01.gaugeDensity r.beta U
  have h (b : List (r.slots → ℂ)) :
      (Complex.normSq (originalCorrected r U (singleRows b).rows) : ℂ) =
      w^2 * (Complex.normSq (amplitude (r.actualD U) b) : ℂ) := by
    rw [amplitude_weighted,map_mul,Complex.ofReal_mul,Complex.normSq_ofReal,
        Complex.ofReal_mul,pow_two]
  have g (d : Division (PairLabel r.geometry.n)) :
      weightedOccupation r U d.1 * weightedOccupation r U d.2 =
      w^2 * (occupation (r.actualD U) 0 d.1 * occupation (r.actualD U) 0 d.2) := by
    rw [weightedOccupation,weightedOccupation,occupation_weighted,occupation_weighted,
      mul_mul_mul_comm,pow_two]
  simp_rw [h,g,List.sum_map_mul_left]
  by_cases hu : originalActive r U
  · rw [actualU1_square hu]
  unfold originalActive at hu
  simp [w,not_ne_iff.mp hu]

end XuGap

#print axioms XuGap.actualU1_square
#print axioms XuGap.actualU1_weighted_square
