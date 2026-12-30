import TwistedVacuum.Result
import LatticeMove.Move

/-! Use the very same signed move for paired CAR and the physical overlap action. -/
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

open LatticeMove
variable [NeZero n]
variable (τ : Move n)
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (F : Fermions (Slot n) A)

def transported : Fermions (Slot n) A :=
  inFrame F τ.slot.symm (fun j => τ.sgn (τ.slot.symm j).1)

theorem transport_filled (hf : Filled F occupation) : Filled (transported τ F) occupation := by
  apply frame_filled _ _ _ hf
  · intro i
    rw [← Complex.star_def,τ.sgn_star,τ.sgn_sq]
  · intro i
    rfl

theorem creation_at (j : Slot n) :
    (transported τ F).creation j = τ.sgn j.1 • F.creation (τ.slot j) := by
  change conj (τ.sgn (τ.slot.symm (τ.slot j)).1) • F.creation (τ.slot j) = _
  rw [Equiv.symm_apply_apply,← Complex.star_def,τ.sgn_star]

theorem removal_at (j : Slot n) :
    (transported τ F).removal j = τ.sgn j.1 • F.removal (τ.slot j) := by
  change τ.sgn (τ.slot.symm (τ.slot j)).1 • F.removal (τ.slot j) = _
  rw [Equiv.symm_apply_apply]

theorem transported_letter (p : Bool) (j : Slot n) :
    letter (transported τ F) (p,j) = τ.sgn j.1 • letter F (p,τ.slot j) := by
  cases p
  · exact removal_at τ F j
  · exact creation_at τ F j

#print axioms PairedWords.transported
#print axioms PairedWords.transport_filled
#print axioms PairedWords.creation_at
#print axioms PairedWords.removal_at
#print axioms PairedWords.transported_letter

end PairedWords
end
