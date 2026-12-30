import TwistedVacuum.Monomial

/-! The signed reflection on physical spinor rows, in the stored thermal seam convention. -/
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

def partner : Fin 4 → Fin 4 := ![1,0,3,2]

def orientation : Fin 4 → ℂ := ![1,-1,1,-1]

def target (a i : Fin 4) := mateSpin a (partner i)

def factorS (a i : Fin 4) := -(orientation i * conj (phaseSpin a (partner i)))

theorem partner_twice (i : Fin 4) : partner (partner i) = i := by
  revert i
  decide

theorem orientation_conj (i : Fin 4) : conj (orientation i) = orientation i := by
  fin_cases i <;> norm_num [orientation]

theorem orientation_flip (i : Fin 4) : orientation (partner i) = -orientation i := by
  fin_cases i <;> norm_num [orientation,partner] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero]

theorem target_partner (a i : Fin 4) : partner (target a i) = mateSpin a i := by
  revert a i
  decide

theorem target_flips (a i : Fin 4) : decide ((target a i).val < 2) = !decide (i.val < 2) := by
  revert a i
  decide

theorem factor_phase (a i : Fin 4) :
    factorS a i * orientation (target a i) = phaseSpin a i := by
  fin_cases a <;> fin_cases i <;>
    norm_num [factorS,target,orientation,partner,mateSpin,phaseSpin] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;>
    norm_num

theorem spinJ_entry (i j : Fin 4) :
    spinJ i j = if j = partner i then orientation i else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [spinJ,partner,orientation] <;>
    split <;> first | rfl | contradiction

#print axioms PairedWords.partner
#print axioms PairedWords.orientation
#print axioms PairedWords.target
#print axioms PairedWords.factorS
#print axioms PairedWords.partner_twice
#print axioms PairedWords.orientation_conj
#print axioms PairedWords.orientation_flip
#print axioms PairedWords.target_partner
#print axioms PairedWords.target_flips
#print axioms PairedWords.factor_phase
#print axioms PairedWords.spinJ_entry

end PairedWords
end
