import PairedWords.Column
import TwistedVacuum.Bilinear

/-! Check the two Majorana conventions against the literal paired-state operators. -/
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
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)

theorem full_spinor (x : Site n) (i : Fin 4) (c : Fin 3) :
    spinor F true x i c = F.removal (x,i,c) +
      ∑ j, spinJ i j • F.creation (x,j,c) := by
  simp [spinor,takeD,takeC,letter,spinJ_entry,ite_smul]

theorem centered_spinor (x : Site n) (i : Fin 4) (c : Fin 3) :
    spinor F false x i c =
      if i.val < 2 then ∑ j, spinJ i j • F.creation (x,j,c) else F.removal (x,i,c) := by
  by_cases h : i.val < 2 <;> simp [spinor,takeD,takeC,letter,spinJ_entry,ite_smul,h]

theorem from_bilinear (x : Site n) (i : Fin 4) (c : Fin 3) :
    spinor (bitFermions occupation) false x i c = centeredX (x,c) i := by
  fin_cases i <;> norm_num [spinor,takeD,takeC,orientation,partner,bit_letter,centeredX,seat] <;> rfl

#print axioms PairedWords.full_spinor
#print axioms PairedWords.centered_spinor
#print axioms PairedWords.from_bilinear

end PairedWords
end
