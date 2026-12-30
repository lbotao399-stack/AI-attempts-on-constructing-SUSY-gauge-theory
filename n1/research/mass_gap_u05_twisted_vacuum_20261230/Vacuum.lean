import TwistedVacuum.Kernel
import TwistedVacuum.Pairing
import TwistedVacuum.Unique

/-! One definition of the microscopic filled-state functional for all four axes. -/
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

def physicalWeight (u m : ℝ) (S : Axes) (U : Config n) : ℝ :=
  comparison (bitFermions occupation) u m S U

theorem physical_change (hn : EvenBox n) (a : Fin 4) (u m : ℝ) (S : Axes)
    (U : Config n) : physicalWeight u m S U = comparison (physical hn a) u m S U := by
  letI : DecidableEq (Mode n a) := inferInstance
  exact functional_eq _ _ (bit_filled occupation) (physical_filled hn a) (mixed S U) u m

def enter (a : Fin 4) (_ : Config n) := initialVector occHalf (prepare n a false)
def leave (a : Fin 4) (m : ℝ) (_ : Config n) := exponential (m • prepare n a true)

theorem pasted_heat (hn : EvenBox n) (a : Fin 4) {u : ℝ} (hu : 0 ≤ u) (m : ℝ)
    (S : Axes) (U V : Config n) :
    physicalWeight u m S (paste a U V) =
      twisted (localDrift (restricted a S) u) (scatter edgeVector u) (enter a)
        (leave a m) occHalf (doubledSign (edgeSign S)) U V := by
  rw [physical_change hn a,comparison,functional,heat,adapted_action hn a S U V,
    packed_Wilson hn a S U V]
  exact kernel_read occHalf (restricted a S) edgeVector (edgeSign S) U V
    (restricted_trace hn a S V) (restricted_star a S V)
    (prepare n a false) (prepare n a true) (initial (physical hn a))
    (insertion (physical hn a)) (start_action hn a) (mass_action hn a) hu m

#print axioms TwistedVacuum.physicalWeight
#print axioms TwistedVacuum.physical_change
#print axioms TwistedVacuum.enter
#print axioms TwistedVacuum.leave
#print axioms TwistedVacuum.pasted_heat

end TwistedVacuum
end
