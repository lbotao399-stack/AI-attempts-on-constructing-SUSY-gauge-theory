import PairedWords.GaugeRows

/-! Changing every slot is equivalent to moving the CAR generators themselves. -/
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
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (F : Fermions (Slot n) A)

omit [NeZero n] in
theorem change_slot (x : Site n) (α : Fin 4) (a : Fin 3) :
    changeSlots g (FreeAlgebra.ι ℂ (x,α,a)) =
    ∑ b, adMatrix (g x) b a • FreeAlgebra.ι ℂ (x,α,b) := by
  rw [change_generator,LatticeGap.row,Fintype.sum_prod_type,Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single α]
    · simp [frame_entry]
    · intro β _ hb
      simp [frame_entry,hb]
    · simp
  · intro y _ hy
    simp [frame_entry,Ne.symm hy]
  · simp

omit [NeZero n] in
theorem read_frame (b : Bool) :
    (readObs F b).comp (changeSlots g) = readObs (rebase F (gaugeFrame g)) b := by
  refine FreeAlgebra.hom_ext (funext fun i => ?_)
  rcases i with ⟨x,α,a⟩
  simp only [Function.comp_apply,AlgHom.comp_apply,change_slot,map_sum,map_smul,
    read_slot,col,rotated_field,mix]

#print axioms PairedWords.change_slot
#print axioms PairedWords.read_frame

end PairedWords
end
