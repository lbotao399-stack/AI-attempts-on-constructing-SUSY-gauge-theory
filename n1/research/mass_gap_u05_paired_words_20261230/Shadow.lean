import PairedWords.Bar
import TwistedVacuum.ComplexGauge

/-! The two signed reflected frames transform by the reflected site gauge change. -/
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
variable {F G : Fermions (Slot n) (Carrier (Slot n))} {b : Bool}

def Matching (a : Fin 4) (b : Bool) (F G : Fermions (Slot n) (Carrier (Slot n))) : Prop :=
  ∀ u : Letter (Mode n a), bar (symbol G u) = signBit b • anti F u

theorem reflected_frame (a : Fin 4) (b : Bool) :
    Matching a b (bitFermions occupation) (shadow a b (bitFermions (occupation (n := n)))) := by
  intro u
  let i : Slot n := (u.2.1.val,u.2.2)
  have h := frame_letter (holes (bitFermions (occupation (n := n))))
    (invertSlots a) (unitPhase a b) u.1 ((invertSlots a).symm i)
  rw [Equiv.apply_symm_apply,holes_letter] at h
  change bar (letter _ (u.1, i)) = _
  rw [shadow,h,bar_smul,phase_flip,bit_letter,bar_act,anti,bit_letter,
    smul_smul,smul_smul,mul_assoc]
  rfl

theorem mirror_rebase (h : Matching a b F G) (g : Site n → SU2) :
    Matching a b (rebase F (gaugeFrame g)) (rebase G (gaugeFrame (g ∘ reflect a))) := by
  rintro ⟨p,x,i,c⟩
  simp only [symbol,anti,reflectPair,local_change,blend,map_sum,bar_smul,
    Finset.smul_sum,Function.comp_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  have e := h (p,x,i,j)
  simp only [symbol,anti,reflectPair] at e
  rw [e,show conj (adMatrix (g (reflect a x.val)) j c) = adMatrix (g (reflect a x.val)) j c
    from by simp [adMatrix]]
  simp only [smul_smul]
  congr 1
  ring

#print axioms PairedWords.Matching
#print axioms PairedWords.reflected_frame
#print axioms PairedWords.mirror_rebase

end PairedWords
end
