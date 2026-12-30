import TwistedVacuum.SelfAdjoint
import TwistedVacuum.Modes
import TwistedVacuum.Sandwich

/-! Trace cancellation and self-adjointness of the actual compressed Wilson operator. -/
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
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

def restricted (a : Fin 4) (S : Axes) (U : Config n) : Mat (Mode n a) :=
  fun i j => mixed (S.erase a) U (i.1.val,i.2) (j.1.val,j.2)

theorem restricted_star (a : Fin 4) (S : Axes) (U : Config n) :
    star (restricted a S U) = restricted a S U := by
  ext i j
  exact congrFun (congrFun (hermitian (S.erase a) U) (i.1.val,i.2)) (j.1.val,j.2)

theorem restricted_trace (hn : EvenBox n) (a : Fin 4) (S : Axes) (U : Config n) :
    Matrix.trace (restricted a S U) = 0 := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun i _ => trace_site hn (S.erase a) U i.val

theorem source_repeat (a : Fin 4) (S : Axes) (U : Config n) :
    restricted a (S.erase a) U = restricted a S U := by
  unfold restricted
  rw [Finset.erase_idem]

#print axioms TwistedVacuum.restricted
#print axioms TwistedVacuum.restricted_star
#print axioms TwistedVacuum.restricted_trace
#print axioms TwistedVacuum.source_repeat

end TwistedVacuum
end
