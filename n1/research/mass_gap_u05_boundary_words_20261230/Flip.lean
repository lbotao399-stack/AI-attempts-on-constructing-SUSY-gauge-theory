import BoundaryWords.SeamMap

/-! The full reflected Wilson block on the all-antiperiodic torus. The normal hopping direction reverses. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}

theorem flip_side (U : Config n) (x y : Site n) (h : μ ≠ a) :
    segment ∅ (mirror a U) μ x y = reflected a (segment ∅ U μ (reflect a x) (reflect a y)) := by
  simp only [TwistedVacuum.segment,forward_reflect h,mirror_side U x h,mirror_side U y h,
    map_add,apply_ite (reflected a),map_zero,reflected_term _ (commute_hop h _)]

theorem flip_across (U : Config n) (x y : Site n) (a : Fin 4) :
    segment ∅ (mirror a U) a x y = reflected a (segment ∅ U a (reflect a x) (reflect a y)) := by
  simp only [TwistedVacuum.segment,backward_reflect,map_add,apply_ite (reflected a),map_zero,
    reflected_term _ (swap_hop _ _),Bool.not_false,Bool.not_true]
  rw [add_comm]
  congr 1
  · split
    · rename_i e
      subst x
      rw [mirror_across,star_star,back]
    · rfl
  · split
    · rename_i e
      subst y
      rw [mirror_across,back]
    · rfl

theorem flip_wilson (U : Config n) (a : Fin 4) (x y : Site n) :
    siteBlock x y (wilsonH (mirror a U)) =
      reflected a (siteBlock (reflect a x) (reflect a y) (wilsonH U)) := by
  rw [← mixed_A,← mixed_A U,block_formula,block_formula,map_add,map_smul,map_sum]
  congr 1
  · simp only [reflected_eq,apply_ite (reflected a),reflected_grading,map_zero]
  · exact Finset.sum_congr rfl fun μ _ => by
      by_cases h : μ = a
      · subst μ
        exact flip_across U x y a
      · exact flip_side U x y h

#print axioms BoundaryWords.flip_side
#print axioms BoundaryWords.flip_across
#print axioms BoundaryWords.flip_wilson

end BoundaryWords
end
