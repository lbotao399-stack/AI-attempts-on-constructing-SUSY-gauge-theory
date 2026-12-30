import PairedWords.Cardinality
import PairedWords.Reading
import PairedWords.ReflectLinks

/-! One gauge law on the positive-half observable controls both sides. -/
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
variable {J K : Type} [Fintype J] [Fintype K]
variable [NeZero n]

def Poly.Invariant (P : Poly n a J) : Prop :=
  ∀ (F : Fermions (Slot n) (Carrier (Slot n))), Filled F occupation →
    ∀ (g : Site n → SU2) (U : Config n),
      front P F (gauge ∅ g U) = front P (rebase F (gaugeFrame g)) U

theorem rear_change (P : Poly n a J) (h : P.Invariant) (g : Site n → SU2) (U : Config n) :
    rear P (bitFermions occupation) (gauge ∅ g U) =
    rear P (rebase (bitFermions occupation) (gaugeFrame g)) U := by
  rw [rearrange P _ _ (reflected_frame a false) (reflected_frame a true),reflect_gauge,
    h _ (shadow_filled (bit_filled occupation) a false),
    h _ (shadow_filled (bit_filled occupation) a true)]
  exact (rearrange P _ _ (mirror_rebase (reflected_frame a false) g)
    (mirror_rebase (reflected_frame a true) g)).symm

theorem gauge_reading (P : Poly n a J) (Q : Poly n a K) (hp : P.Invariant) (hq : Q.Invariant)
    (u m : ℝ) (g : Site n → SU2) (U : Config n) :
    matrixValue P Q u m (gauge ∅ g U) = matrixValue P Q u m U := by
  have hf := bit_filled (occupation (n := n))
  have hr : Filled (rebase (bitFermions occupation) (gaugeFrame g)) occupation :=
    rebase_filled hf (by rw [frame_real,frame_in]) (frame_occupied g)
  rw [matrixValue,matrixValue,← change_basis P Q _ _ hr hf u m U,pairedValue,
    pairedValue,rear_change P hp,hq _ hf,heat,heat,mixed_gauge,initial_invariant,
    insertion_invariant,quantize_congr]
  rfl

#print axioms PairedWords.Poly.Invariant
#print axioms PairedWords.rear_change
#print axioms PairedWords.gauge_reading

end PairedWords
end
