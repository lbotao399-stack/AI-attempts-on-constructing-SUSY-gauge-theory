import PairedWords.GaugeSpin
import PairedWords.RawSlot

/-! Put the transpose on the observation. In a spin derivative the left factor stays at the base point. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n)

def changeSlots (g : Site n → SU2) : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun i => row ((gaugeFrame g)ᵀ i)

omit [NeZero n] in
theorem change_generator (i : Slot n) :
    changeSlots g (FreeAlgebra.ι ℂ i) = row ((gaugeFrame g)ᵀ i) := FreeAlgebra.lift_ι_apply _ _

omit [NeZero n] in
theorem change_row (M : Op n) (i : Slot n) :
    changeSlots g (row (M i)) = row ((M * star (gaugeFrame g)) i) := by
  rw [← frame_real]
  simp only [LatticeGap.row,map_sum,map_smul,change_generator,Matrix.mul_apply,
    Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]

omit [NeZero n] in
theorem frame_row (M : Op n) (x : Site n) (α : Fin 4) (a : Fin 3) (j : Slot n) :
    (gaugeFrame g * M) (x,α,a) j =
    ∑ b, adMatrix (g x) a b * M (x,α,b) j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single α]
    · simp [frame_entry]
    · intro β _ hb
      simp [frame_entry,Ne.symm hb]
    · simp
  · intro y _ hy
    simp [frame_entry,hy]
  · simp

theorem gauge_row (ds : List (Fin 4)) (x : Site n) (α : Fin 4) (a : Fin 3) :
    row (spinDiffs (gauge ∅ g U) ds (x,α,a)) =
      ∑ b, adMatrix (g x) a b • changeSlots g (row (spinDiffs U ds (x,α,b))) := by
  rw [spin_gauge,Matrix.mul_assoc]
  simp only [change_row]
  simp only [LatticeGap.row,frame_row,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]

#print axioms PairedWords.changeSlots
#print axioms PairedWords.change_generator
#print axioms PairedWords.change_row
#print axioms PairedWords.frame_row
#print axioms PairedWords.gauge_row

end PairedWords
end
