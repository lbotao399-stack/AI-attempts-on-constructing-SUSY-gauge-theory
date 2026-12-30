import TwistedVacuum.Modes
import TwistedVacuum.BothSides
import TwistedVacuum.Coordinates
import TwistedVacuum.SelfAdjoint

/-! The complete filled representation in the coordinates adapted to an axis. -/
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

def occHalf (l : Mode n a) : Bool := decide (l.2.1.val < 2)

theorem slots_low (hn : EvenBox n) (a : Fin 4) (l : Mode n a) :
    slots hn a (false,l) = (l.1.val,l.2) := rfl

theorem slots_high (hn : EvenBox n) (a : Fin 4) (l : Mode n a) :
    slots hn a (true,l) = (reflect a l.1.val,reflectPair a l.2) := rfl

theorem split_filling (hn : EvenBox n) (a : Fin 4) (l : Bool × Mode n a) :
    occupation (slots hn a l) = splitOcc occHalf l := by
  rcases l with ⟨b,i⟩
  cases b
  · rfl
  · exact mate_flip a i.2.1

def physical (hn : EvenBox n) (a : Fin 4) :
    Fermions (Slot n) (Super (Mode n a)) :=
  inFrame (twoSides occHalf) (slots hn a) modePhase

theorem physical_filled (hn : EvenBox n) (a : Fin 4) :
    Filled (physical hn a) occupation := by
  letI : DecidableEq (Mode n a) := inferInstance
  exact frame_filled (twoSides (occHalf (n := n) (a := a))) (slots hn a) modePhase
    (two_filled _) mode_unit (split_filling hn a)

def adapted [NeZero n] (hn : EvenBox n) (a : Fin 4) (S : Axes)
    (U V : Config n) : Mat (Bool × Mode n a) :=
  changed (slots hn a) modePhase (mixed S (paste a U V))

theorem adapted_hermitian [NeZero n] (hn : EvenBox n) (a : Fin 4) (S : Axes)
    (U V : Config n) : star (adapted hn a S U V) = adapted hn a S U V :=
  changed_star _ _ _ (hermitian S _)

theorem adapted_action [NeZero n] (hn : EvenBox n) (a : Fin 4) (S : Axes)
    (U V : Config n) :
    quantize (physical hn a) (mixed S (paste a U V)) =
      quantize (twoSides occHalf) (adapted hn a S U V) :=
  quantize_change _ _ _ _

#print axioms TwistedVacuum.occHalf
#print axioms TwistedVacuum.slots_low
#print axioms TwistedVacuum.slots_high
#print axioms TwistedVacuum.split_filling
#print axioms TwistedVacuum.physical
#print axioms TwistedVacuum.physical_filled
#print axioms TwistedVacuum.adapted
#print axioms TwistedVacuum.adapted_hermitian
#print axioms TwistedVacuum.adapted_action

end TwistedVacuum
end
