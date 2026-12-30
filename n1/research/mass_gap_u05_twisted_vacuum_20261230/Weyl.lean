import TwistedVacuum.ModeState

/-! Oriented onsite pairs. The phase product compensates precisely the exchange of Weyl indices. -/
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

def startSpin (b : Bool) : Fin 4 := if b then 0 else 2

def endSpin (b : Bool) : Fin 4 := if b then 1 else 3

theorem left_index (a : Fin 4) (b : Bool) :
    mateSpin a (startSpin b) = if a.val < 2 then endSpin (!b) else startSpin (!b) := by
  revert a b
  decide

theorem right_index (a : Fin 4) (b : Bool) :
    mateSpin a (endSpin b) = if a.val < 2 then startSpin (!b) else endSpin (!b) := by
  revert a b
  decide

theorem weyl_phase (a : Fin 4) (p b : Bool) :
    phaseBy p (phaseSpin a (startSpin b)) * phaseBy p (phaseSpin a (endSpin b)) =
      if a.val < 2 then -1 else 1 := by
  fin_cases a <;> cases p <;> cases b <;>
    norm_num [startSpin,endSpin,phaseBy,phaseSpin] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;>
    norm_num

def onsite {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (F : Fermions (Slot n) A) (p b : Bool) (x : Site n) (c : Fin 3) : A :=
  letter F (p,x,startSpin b,c) * letter F (p,x,endSpin b,c)

def smallPair (p b : Bool) (x : Lower n a) (c : Fin 3) : Carrier (Mode n a) :=
  act p (x,startSpin b,c) * act p (x,endSpin b,c)

theorem small_star (p b : Bool) (x : Lower n a) (c : Fin 3) :
    (smallPair (!p) b x c)ᴴ = act p (x,endSpin b,c) * act p (x,startSpin b,c) := by
  rw [smallPair,Matrix.conjTranspose_mul,act_star,act_star,Bool.not_not]

theorem pair_reverse (p b : Bool) (x : Lower n a) (c : Fin 3) :
    smallPair p b x c = -(smallPair (!p) b x c)ᴴ := by
  rw [small_star,smallPair]
  apply eq_neg_of_add_eq_zero_left
  apply act_other
  cases b <;> simp [startSpin,endSpin]

#print axioms TwistedVacuum.startSpin
#print axioms TwistedVacuum.endSpin
#print axioms TwistedVacuum.left_index
#print axioms TwistedVacuum.right_index
#print axioms TwistedVacuum.weyl_phase
#print axioms TwistedVacuum.onsite
#print axioms TwistedVacuum.smallPair
#print axioms TwistedVacuum.small_star
#print axioms TwistedVacuum.pair_reverse

end TwistedVacuum
end
