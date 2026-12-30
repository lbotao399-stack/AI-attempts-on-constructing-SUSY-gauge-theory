import PairedWords.Holes
import PairedWords.Partial

/-! Entrywise conjugation preserves multiplication order in the occupation basis. -/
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
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def bar : Carrier Q →+* Carrier Q := (starRingEnd ℂ).mapMatrix

theorem bar_smul (c : ℂ) (X : Carrier Q) : bar (c • X) = conj c • bar X := by
  ext i j
  simp only [bar,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]

theorem bar_act (p : Bool) (i : Q) : bar (act p i) = act p i := by
  ext r s
  have ht (k : Q) : conj (factors i r k) = factors i r k := by
    by_cases e : label k < label i <;> cases b : r k <;> simp [factors,e,b,signBit]
  by_cases h : r i = p <;> by_cases e : s = toggle i r <;>
    simp [bar,act,h,e,stringSign,ht]

def shadow (a : Fin 4) (b : Bool) (F : Fermions (Slot n) (Carrier (Slot n))) :=
  inFrame (holes F) (invertSlots a) (unitPhase a b)

theorem shadow_filled {F : Fermions (Slot n) (Carrier (Slot n))} (hf : Filled F occupation)
    (a : Fin 4) (b : Bool) : Filled (shadow a b F) occupation := by
  exact frame_filled _ _ _ (holes_filled hf) (unitPhase_unit a b) (fun i => mate_flip a i.2.1)

theorem phase_flip (a : Fin 4) (b p : Bool) (i : Slot n) :
    conj (phaseBy p (unitPhase a b ((invertSlots a).symm i))) =
      signBit b * (holePhase p * phaseBy p (phaseSpin a i.2.1)) := by
  have hc : conj (signBit b) = signBit b := by cases b <;> simp [signBit]
  cases p <;> simp [phaseBy,unitPhase,holePhase,invertSlots,reflectPair,mate_involutive,hc]

#print axioms PairedWords.bar
#print axioms PairedWords.bar_smul
#print axioms PairedWords.bar_act
#print axioms PairedWords.shadow
#print axioms PairedWords.shadow_filled
#print axioms PairedWords.phase_flip

end PairedWords
end
