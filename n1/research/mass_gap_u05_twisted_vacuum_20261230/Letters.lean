import TwistedVacuum.Weyl

/-! Both oriented pairs in physical slots, expressed before applying the spin reflection. -/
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

theorem low_letter (hn : EvenBox n) (p : Bool) (x : Lower n a) (j : Local) :
    letter (physical hn a) (p,x.val,j) = first p (x,j) := by
  have e := frame_letter (twoSides (occHalf (n := n) (a := a))) (slots hn a)
    modePhase p (false,x,j)
  rw [slots_low,sides_letter] at e
  simpa only [modePhase,Bool.false_eq_true,ite_false,
    show phaseBy p 1 = 1 from by cases p <;> simp [phaseBy],one_smul,sideAct] using e

theorem high_letter (hn : EvenBox n) (p : Bool) (x : Lower n a) (j : Local) :
    letter (physical hn a) (p,reflect a x.val,reflectPair a j) =
      phaseBy p (phaseSpin a j.1) • secondSide p (x,j) := by
  have e := frame_letter (twoSides (occHalf (n := n) (a := a))) (slots hn a)
    modePhase p (true,x,j)
  rw [slots_high,sides_letter] at e
  exact e

theorem low_pair (hn : EvenBox n) (p b : Bool) (x : Lower n a) (c : Fin 3)
    (X : Carrier (Mode n a)) :
    onsite (physical hn a) p b x.val c X = smallPair p b x c * X := by
  rw [onsite,low_letter hn p x,low_letter hn p x,first_first,smallPair]

theorem high_two (hn : EvenBox n) (p b : Bool) (x : Lower n a) (c : Fin 3)
    (X : Carrier (Mode n a)) :
    (letter (physical hn a) (p,reflect a x.val,reflectPair a (startSpin b,c)) *
      letter (physical hn a) (p,reflect a x.val,reflectPair a (endSpin b,c))) X =
      (if a.val < 2 then (-1 : ℂ) else 1) • (-(X * (smallPair (!p) b x c)ᴴ)) := by
  rw [high_letter hn p x,high_letter hn p x,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,smul_smul,
    ← ContinuousLinearMap.mul_apply,second_second,small_star]
  have h : holePhase p * holePhase p = -1 := by cases p <;> simp [holePhase]
  rw [h,neg_smul,one_smul]
  exact congrArg (fun z : ℂ => z • (-(X * (act p (x,endSpin b,c) *
    act p (x,startSpin b,c))))) (weyl_phase a p b)

#print axioms TwistedVacuum.low_letter
#print axioms TwistedVacuum.high_letter
#print axioms TwistedVacuum.low_pair
#print axioms TwistedVacuum.high_two

end TwistedVacuum
end
