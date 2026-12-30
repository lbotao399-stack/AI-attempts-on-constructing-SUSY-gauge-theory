import TwistedVacuum.Onsite
import TwistedVacuum.Assemble

/-! The original site sums on the full lattice act separately on the two matrix indices. -/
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

def prepare (n : ℕ) (a : Fin 4) (b : Bool) : Carrier (Mode n a) :=
  ∑ x, ∑ c, sitePair b x c

def pairSum (hn : EvenBox n) (a : Fin 4) (b : Bool) : Super (Mode n a) :=
  ∑ x, ∑ c, physicalPair hn a b x c

theorem pair_sum (hn : EvenBox n) (a : Fin 4) (b : Bool) (X : Carrier (Mode n a)) :
    pairSum hn a b X = prepare n a b * X + X * (prepare n a b)ᴴ :=
  assemble (sites hn a) (physicalPair hn a b) (sitePair b) X
    (fun x c => onsite_low hn b x c X) (fun x c => onsite_high hn b x c X)

theorem start_action (hn : EvenBox n) (a : Fin 4) (X : Carrier (Mode n a)) :
    initial (physical hn a) X = prepare n a false * X + X * (prepare n a false)ᴴ :=
  pair_sum hn a false X

theorem mass_action (hn : EvenBox n) (a : Fin 4) (X : Carrier (Mode n a)) :
    insertion (physical hn a) X = prepare n a true * X + X * (prepare n a true)ᴴ :=
  pair_sum hn a true X

#print axioms TwistedVacuum.prepare
#print axioms TwistedVacuum.pairSum
#print axioms TwistedVacuum.pair_sum
#print axioms TwistedVacuum.start_action
#print axioms TwistedVacuum.mass_action

end TwistedVacuum
end
