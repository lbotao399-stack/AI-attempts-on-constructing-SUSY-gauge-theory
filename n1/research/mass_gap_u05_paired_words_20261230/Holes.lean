import TwistedVacuum.ModeState

/-! Swap creation and removal, then reflect the occupied slots and insert a unit phase. -/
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

def holes {I : Type} (F : Fermions I A) : Fermions I A :=
  ⟨F.removal,F.creation,F.vacuum⟩

theorem holes_letter {I : Type} (F : Fermions I A) (p : Bool) (i : I) :
    letter (holes F) (p,i) = letter F (!p,i) := by cases p <;> rfl

theorem holes_filled {I : Type} [DecidableEq I] {r : I → Bool} {F : Fermions I A}
    (hf : Filled F r) : Filled (holes F) (fun i => !r i) := by
  constructor
  · exact hf.normalized
  · rintro ⟨p,i⟩ ⟨q,j⟩
    rw [holes_letter,holes_letter,hf.car]
    simp [contraction]
  · rintro ⟨p,i⟩ h X
    rw [holes_letter]
    change p ≠ !r i at h
    exact hf.left (!p,i) (by intro e; apply h; rw [← e,Bool.not_not]) X
  · rintro ⟨p,i⟩ h X
    rw [holes_letter]
    change p = !r i at h
    exact hf.right (!p,i) (by simp [h]) X

def invertSlots (a : Fin 4) : Slot n ≃ Slot n where
  toFun i := (reflect a i.1,reflectPair a i.2)
  invFun i := (reflect a i.1,reflectPair a i.2)
  left_inv i := by simp [reflect_twice,reflect_pair_twice]
  right_inv i := by simp [reflect_twice,reflect_pair_twice]

def unitPhase (a : Fin 4) (b : Bool) (i : Slot n) : ℂ :=
  signBit b * conj (Complex.I * phaseSpin a (mateSpin a i.2.1))

theorem unitPhase_unit (a : Fin 4) (b : Bool) (i : Slot n) :
    unitPhase a b i * conj (unitPhase a b i) = 1 := by
  let z := phaseSpin a (mateSpin a i.2.1)
  have hc : conj (signBit b) = signBit b := by cases b <;> simp [signBit]
  unfold unitPhase
  rw [map_mul _ (signBit b),hc,starRingEnd_self_apply,map_mul,Complex.conj_I]
  calc
    _ = (signBit b * signBit b) * (-(Complex.I * Complex.I)) * (z * conj z) := by
      dsimp [z]; ring
    _ = 1 := by rw [sign_inv,Complex.I_mul_I,show z * conj z = 1 from phase_unit _ _]; norm_num

#print axioms PairedWords.holes
#print axioms PairedWords.holes_letter
#print axioms PairedWords.holes_filled
#print axioms PairedWords.invertSlots
#print axioms PairedWords.unitPhase
#print axioms PairedWords.unitPhase_unit

end PairedWords
end
