import TwistedVacuum.Reading
import TwistedVacuum.ComplexKernel
import TwistedVacuum.Vacuum

/-! Gluing and complex conjugation for the microscopic weight. -/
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

def zWeight (u m : ℝ) (S : Axes) (U : Config n) : ℂ :=
  value (bitFermions occupation) (mixed S U) u m

theorem change_fock (hn : EvenBox n) (a : Fin 4) (u m : ℝ) (S : Axes)
    (U : Config n) : zWeight u m S U = value (physical hn a) (mixed S U) u m := by
  letI : DecidableEq (Mode n a) := inferInstance
  exact value_eq _ _ (bit_filled occupation) (physical_filled hn a) (mixed S U) u m

theorem pasted_value (hn : EvenBox n) (a : Fin 4) {u : ℝ} (hu : 0 ≤ u) (m : ℝ)
    (S : Axes) (U V : Config n) :
    zWeight u m S (paste a U V) =
      complexFlow (localDrift (restricted a S) u) (scatter edgeVector u) (enter a)
        (leave a m) occHalf (doubledSign (edgeSign S)) U V := by
  rw [change_fock hn a,value,heat,adapted_action hn a S U V,
    packed_Wilson hn a S U V]
  exact kernel_pair occHalf (restricted a S) edgeVector (edgeSign S) U V
    (restricted_trace hn a S V) (restricted_star a S V)
    (prepare n a false) (prepare n a true) (initial (physical hn a))
    (insertion (physical hn a)) (start_action hn a) (mass_action hn a) hu m


theorem pasted_swap (hn : EvenBox n) (a : Fin 4) {u : ℝ} (hu : 0 ≤ u) (m : ℝ)
    (S : Axes) (U V : Config n) :
    conj (zWeight u m S (paste a U V)) = zWeight u m S (paste a V U) := by
  rw [pasted_value hn a hu,pasted_value hn a hu,complex_swap]

#print axioms TwistedVacuum.zWeight
#print axioms TwistedVacuum.change_fock
#print axioms TwistedVacuum.pasted_value
#print axioms TwistedVacuum.pasted_swap

end TwistedVacuum
end
