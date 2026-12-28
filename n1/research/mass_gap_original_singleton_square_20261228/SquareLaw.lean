import XuGap.AnchoredPhase

/-!
# Square and normalization at arbitrary finite cutoff

The weighted square is pointwise. Products of the weighted
coefficients contain the square of the same gauge factor.
The first-moment measure of the theory is unchanged.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {n : ℕ}

abbrev CoefficientSpace (n : ℕ) := EuclideanSpace ℂ (Finset (Slot n))

def centeredKet (D : Op n) : CoefficientSpace n :=
  (EuclideanSpace.equiv _ ℂ).symm (basisAmplitude D)

theorem unit_of_coefficients {I : Type*} [Fintype I] (x : I → ℂ)
    (h : ∑ i, ‖x i‖^2 = 1) : ‖(EuclideanSpace.equiv I ℂ).symm x‖ = 1 := by
  have he : ‖(EuclideanSpace.equiv I ℂ).symm x‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact h
  exact (sq_eq_one_iff.mp he).resolve_right (by
    have := norm_nonneg ((EuclideanSpace.equiv I ℂ).symm x)
    linarith)

theorem centeredKet_unit {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}
    (hu : originalActive r U) : ‖centeredKet (r.actualD U)‖ = 1 :=
  unit_of_coefficients _ (actualU1_basis_norm hu)

variable (r : ActualU1FiniteRegulator)

structure OriginalSquareLaw : Prop where
  paired : OriginalPairedLaw r
  square : ∀ U : r.gaugeConfig, originalActive r U → ∀ l : List (PairLabel r.geometry.n),
    ((slotChoices rowChoice l).map (amplitudeSquare (r.actualD U))).sum =
    ((divisions l).map fun d =>
      occupation (r.actualD U) 0 d.1 * occupation (r.actualD U) 0 d.2).sum
  weighted : ∀ (U : r.gaugeConfig) (l : List (PairLabel r.geometry.n)),
    ((slotChoices rowChoice l).map fun b =>
      (Complex.normSq (originalCorrected r U (singleRows b).rows) : ℂ)).sum =
    ((divisions l).map fun d =>
      weightedOccupation r U d.1 * weightedOccupation r U d.2).sum
  probability : ∀ U : r.gaugeConfig, originalActive r U →
    ‖centeredKet (r.actualD U)‖ = 1
  phase : ∀ U : r.gaugeConfig, originalActive r U →
    ((physicalAssignments r.geometry.n).map fun l =>
      sourceSign l * sourceAmplitude (r.actualD U) (pairRows l).rows).sum = 1

theorem actualU1_square_law : OriginalSquareLaw r where
  paired := actualU1_paired_law r
  square := fun _ hu => actualU1_square hu
  weighted := actualU1_weighted_square r
  probability := fun _ hu => centeredKet_unit hu
  phase := fun _ hu => actualU1_source_phase hu

theorem actualU1_stage_square_law (s : ActualU1FiniteStages) (j : ℕ) :
    OriginalSquareLaw (s j) := actualU1_square_law _

end XuGap

#print axioms XuGap.unit_of_coefficients
#print axioms XuGap.centeredKet_unit
#print axioms XuGap.actualU1_square_law
#print axioms XuGap.actualU1_stage_square_law
