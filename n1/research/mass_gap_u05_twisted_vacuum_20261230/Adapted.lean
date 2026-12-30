import TwistedVacuum.ModeState
import TwistedVacuum.Compress
import TwistedVacuum.HighHalf
import TwistedVacuum.Phase

/-! The two diagonal blocks in the paired frame are independent and have opposite signs. -/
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

theorem lower_entry (hn : EvenBox n) (S : Axes) (U V : Config n)
    (i j : Mode n a) :
    adapted hn a S U V (false,i) (false,j) = restricted a S U i j := by
  simp only [adapted,changed,slots_low,modePhase,Bool.false_eq_true,ite_false,map_one,
    one_mul,mul_one]
  exact congrFun (congrFun (low_block hn S U V i.1.property j.1.property) i.2) j.2

theorem upper_entry (hn : EvenBox n) (S : Axes) (U V : Config n)
    (i j : Mode n a) :
    adapted hn a S U V (true,i) (true,j) = -restricted a S V i j := by
  simp only [adapted,changed,slots_high,modePhase,ite_true]
  change conj (phaseSpin a i.2.1) *
    siteBlock (reflect a i.1.val) (reflect a j.1.val) (mixed S (paste a U V))
      (reflectPair a i.2) (reflectPair a j.2) * phaseSpin a j.2.1 = _
  rw [high_block hn S U V i.1.property j.1.property,phase_cancel]
  rfl

#print axioms TwistedVacuum.lower_entry
#print axioms TwistedVacuum.upper_entry

end TwistedVacuum
end
