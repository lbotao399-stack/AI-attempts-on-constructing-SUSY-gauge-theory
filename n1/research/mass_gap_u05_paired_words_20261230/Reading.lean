import PairedWords.Implement
import TwistedVacuum.Pasting

/-! Ordered insertion at the left of the mass, heat and paired initial ket. -/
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
variable {J K : Type} [Fintype J] [Fintype K]
variable [NormedAlgebra ℝ A] [NormedAlgebra ℝ B]
variable [IsScalarTower ℝ ℂ A] [IsScalarTower ℝ ℂ B]
variable [NormOneClass A] [NormOneClass B] [CompleteSpace A] [CompleteSpace B]
variable [NeZero n]

def pairedValue (P : Poly n a J) (Q : Poly n a K) (F : Fermions (Slot n) A)
    (u m : ℝ) (U : Config n) : ℂ :=
  F.vacuum ((rear P F U * front Q F U) * heat F (mixed ∅ U) u m)

def matrixValue (P : Poly n a J) (Q : Poly n a K)
    (u m : ℝ) (U : Config n) : ℂ :=
  pairedValue P Q (bitFermions occupation) u m U

theorem change_basis (P : Poly n a J) (Q : Poly n a K)
    (F : Fermions (Slot n) A) (G : Fermions (Slot n) B)
    (hf : Filled F occupation) (hg : Filled G occupation)
    (u m : ℝ) (U : Config n) :
    pairedValue P Q F u m U = pairedValue P Q G u m U := by
  have h : Implements F G (heat F (mixed ∅ U) u m) (heat G (mixed ∅ U) u m) :=
    ((((implements_insertion F G).real m).exp).mul
      (((implements_action F G (mixed ∅ U)).real u).exp)).mul (implements_initial F G).exp
  exact (((match_rear F G P U).mul (match_front F G Q U)).mul h).read hf hg

theorem to_halves (P : Poly n a J) (Q : Poly n a K) (hn : EvenBox n)
    (u m : ℝ) (U : Config n) :
    matrixValue P Q u m U = pairedValue P Q (physical hn a) u m U := by
  letI : DecidableEq (Mode n a) := inferInstance
  exact change_basis P Q _ _ (bit_filled occupation) (physical_filled hn a) u m U

#print axioms PairedWords.pairedValue
#print axioms PairedWords.matrixValue
#print axioms PairedWords.change_basis
#print axioms PairedWords.to_halves

end PairedWords
end
