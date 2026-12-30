import PairedWords.Row
import TwistedVacuum.Letters

/-! Creation and removal at the two reflected sites in the microscopic basis. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable {A B : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NormedRing B] [NormedAlgebra ℂ B]

def symbol (F : Fermions (Slot n) A) (u : Letter (Mode n a)) : A :=
  letter F (u.1,u.2.1.val,u.2.2)

def anti (F : Fermions (Slot n) A) (u : Letter (Mode n a)) : A :=
  holePhase u.1 • (phaseBy u.1 (phaseSpin a u.2.2.1) •
    letter F (!u.1,reflect a u.2.1.val,reflectPair a u.2.2))

def oneRow (F : Fermions (Slot n) A) (v : Row (Mode n a)) : A :=
  ∑ u, v u • symbol F u

def antiRow (F : Fermions (Slot n) A) (v : Row (Mode n a)) : A :=
  ∑ u, conj (v u) • anti F u

def listOp (F : Fermions (Slot n) A) (w : List (Row (Mode n a))) : A :=
  (w.map (oneRow F)).prod

def antiOp (F : Fermions (Slot n) A) (w : List (Row (Mode n a))) : A :=
  (w.map (antiRow F)).prod

theorem anti_action (hn : EvenBox n) (u : Letter (Mode n a)) :
    anti (physical hn a) u = mirrorAct u := by
  rw [anti,high_letter,mirrorAct,smul_smul (phaseBy _ _)]
  have h : phaseBy u.1 (phaseSpin a u.2.2.1) * phaseBy (!u.1) (phaseSpin a u.2.2.1) = 1 := by
    cases u.1 <;> simp [phaseBy,phase_unit,mul_comm (conj _)]
  rw [h,one_smul]

theorem op_left (hn : EvenBox n) (w : List (Row (Mode n a))) :
    listOp (physical hn a) w = onLeft w := by
  have e : oneRow (a := a) (physical hn a) = leftLetter := by
    funext v
    simp only [oneRow,symbol,low_letter,leftLetter]
  rw [listOp,e,onLeft]

theorem op_right (hn : EvenBox n) (w : List (Row (Mode n a))) :
    antiOp (physical hn a) w = onRight w := by
  have e : antiRow (a := a) (physical hn a) = rightLetter := by
    funext v
    simp only [antiRow,anti_action,rightLetter]
  rw [antiOp,e,onRight]

#print axioms PairedWords.symbol
#print axioms PairedWords.anti
#print axioms PairedWords.oneRow
#print axioms PairedWords.antiRow
#print axioms PairedWords.listOp
#print axioms PairedWords.antiOp
#print axioms PairedWords.anti_action
#print axioms PairedWords.op_left
#print axioms PairedWords.op_right

end PairedWords
end
