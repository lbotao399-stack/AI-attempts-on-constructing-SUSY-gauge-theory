import XuGap.PhysicalProbability
import XuGap.PairDeterminant

/-!
# The finite paired source theorem on the original regulator
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open MeasureTheory
open scoped ComplexOrder

variable (r : ActualU1FiniteRegulator)

structure OriginalPairedLaw : Prop where
  finite : FiniteEulerLaw r
  root : ∀ U : r.gaugeConfig, originalActive r U → ∀ Z : Op r.geometry.n,
    pairShape Z → realCone Z →
    0 ≤ gaugedPair (r.actualD U) Z ∧
    (gaugedPair (r.actualD U) Z)^2 = (r.actualD U + Z * (1-r.actualD U)).det
  labels : ∀ U : r.gaugeConfig, originalActive r U →
    (∀ a, 0 ≤ occupation (r.actualD U) 0 a) ∧
      ((physicalAssignments r.geometry.n).map (occupation (r.actualD U) 0)).sum = 1
  weighted : ∀ U : r.gaugeConfig,
    (∀ a, 0 ≤ weightedOccupation r U a) ∧
      ((physicalAssignments r.geometry.n).map (weightedOccupation r U)).sum =
        (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ)
  average : ∀ (k : ℕ) (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ) (c : ℂ),
    onOriginal r B → (∀ U, originalActive r U → completeMarks r.geometry.n (B U) c) →
    Integrable (fun U => c * originalCorrected r U (B U)) (linkMeasure r.geometry.n) ∧
    0 ≤ c * correctedRead r B

theorem actualU1_paired_law : OriginalPairedLaw r where
  finite := actualU1_euler_and_Ward r
  root := fun _ hu _ hs hz =>
    ⟨actual_gaugedPair_nonneg hu hs hz,gaugedPair_square r (original_pairShape hu) hs⟩
  labels := fun _ hu => actualU1_occupation hu
  weighted := actualU1_weighted_occupation r
  average := fun _ _ _ hc hb => originalPair_read hc hb

theorem actualU1_stage_paired_law (s : ActualU1FiniteStages) (j : ℕ) :
    OriginalPairedLaw (s j) := actualU1_paired_law _

end XuGap

#print axioms XuGap.actualU1_paired_law
#print axioms XuGap.actualU1_stage_paired_law
