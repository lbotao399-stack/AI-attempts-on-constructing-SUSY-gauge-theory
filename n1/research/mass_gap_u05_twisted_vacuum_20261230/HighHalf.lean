import TwistedVacuum.Reversed
import TwistedVacuum.Rotate

/-! The entire negative interior is the reflected positive Wilson operator with independent bonds. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {a μ : Fin 4} {x y : Site n}

theorem reflected_tangent (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (hy : low a y) (e : μ ≠ a) :
    segment S (paste a U V) μ (reflect a x) (reflect a y) =
      reflected a (segment (S.erase a) V μ x y) := by
  simp only [segment,forward_reflect e,opposite_tangent hn S U V hx e,
    opposite_tangent hn S U V hy e,map_add,apply_ite (reflected a),map_zero,
    reflected_term _ (commute_hop e _)]

theorem reflected_normal (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (hy : low a y) :
    segment S (paste a U V) a (reflect a x) (reflect a y) =
      reflected a (segment (S.erase a) V a x y) := by
  simp only [segment,backward_reflect,map_add,apply_ite (reflected a),map_zero,
    reflected_term _ (swap_hop _ _),Bool.not_false,Bool.not_true]
  rw [add_comm]
  congr 1
  · split
    · rename_i e
      rw [opposite_normal hn S U V hy hx e,star_star]
    · rfl
  · split
    · rename_i e
      rw [opposite_normal hn S U V hx hy e]
    · rfl

theorem high_block (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (hy : low a y) :
    siteBlock (reflect a x) (reflect a y) (mixed S (paste a U V)) =
      reflected a (siteBlock x y (mixed (S.erase a) V)) := by
  rw [block_formula,block_formula,map_add,map_smul,map_sum]
  congr 1
  · simp only [reflected_eq,apply_ite (reflected a),reflected_grading,map_zero]
  · exact Finset.sum_congr rfl fun μ _ => by
      by_cases e : μ = a
      · subst μ
        exact reflected_normal hn S U V hx hy
      · exact reflected_tangent hn S U V hx hy e

#print axioms TwistedVacuum.reflected_tangent
#print axioms TwistedVacuum.reflected_normal
#print axioms TwistedVacuum.high_block

end TwistedVacuum
end
