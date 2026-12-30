import TwistedVacuum.Clifford

/-! The chosen spin reflection is monomial in the actual Weyl basis, including the imaginary axes. -/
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

def mateSpin (a : Fin 4) : Fin 4 → Fin 4 :=
  if a.val < 2 then ![3,2,1,0] else ![2,3,0,1]

def phaseSpin : Fin 4 → Fin 4 → ℂ :=
  ![![-Complex.I,-Complex.I,-Complex.I,-Complex.I],
    ![1,-1,1,-1], ![-Complex.I,Complex.I,-Complex.I,Complex.I], ![-1,-1,1,1]]

theorem mate_involutive (a i : Fin 4) : mateSpin a (mateSpin a i) = i := by
  revert a i
  decide

theorem mate_flip (a i : Fin 4) : decide ((mateSpin a i).val < 2) = !decide (i.val < 2) := by
  revert a i
  decide

theorem phase_unit (a i : Fin 4) : phaseSpin a i * conj (phaseSpin a i) = 1 := by
  fin_cases a <;> fin_cases i <;> norm_num [phaseSpin]

theorem rotate_monomial (a i j : Fin 4) : rotateSpin a i j =
    if i = mateSpin a j then phaseSpin a j else 0 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotateSpin,gammaSpin,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four,
      mateSpin,phaseSpin] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;>
    norm_num <;> simp (config := {decide := true})

#print axioms TwistedVacuum.mateSpin
#print axioms TwistedVacuum.phaseSpin
#print axioms TwistedVacuum.mate_involutive
#print axioms TwistedVacuum.mate_flip
#print axioms TwistedVacuum.phase_unit
#print axioms TwistedVacuum.rotate_monomial

end TwistedVacuum
end
