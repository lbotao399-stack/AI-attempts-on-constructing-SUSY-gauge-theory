import PairedWords.Spinor

/-! The raw row uses both terms. The centered row projects them by chirality. -/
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

def takeD (full : Bool) (i : Fin 4) : ℂ :=
  if full || !decide (i.val < 2) then 1 else 0

def takeC (full : Bool) (i : Fin 4) : ℂ :=
  if full || decide (i.val < 2) then orientation i else 0

theorem real_D (b : Bool) (i : Fin 4) : conj (takeD b i) = takeD b i := by
  unfold takeD
  split <;> simp

theorem real_C (b : Bool) (i : Fin 4) : conj (takeC b i) = takeC b i := by
  unfold takeC
  split <;> simp [orientation_conj]

theorem weight_create (b : Bool) (a i : Fin 4) :
    takeD b i * phaseSpin a i = factorS a i * takeC b (target a i) := by
  rw [takeD,takeC,target_flips]
  split
  · rw [one_mul,factor_phase]
  · rw [zero_mul,mul_zero]

theorem weight_remove (b : Bool) (a i : Fin 4) :
    -(takeC b i * conj (phaseSpin a (partner i))) = factorS a i * takeD b (target a i) := by
  rw [takeC,takeD,target_flips,Bool.not_not]
  split
  · rw [mul_one,factorS]
  · rw [zero_mul,neg_zero,mul_zero]

theorem weight_skew (b : Bool) (i : Fin 4) :
    takeD b i * takeC b (partner i) + takeC b i * takeD b (partner i) = 0 := by
  have e : decide ((partner i).val < 2) = decide (i.val < 2) := by
    revert i
    decide
  simp only [takeC,takeD,e,orientation_flip]
  split_ifs <;> ring

#print axioms PairedWords.takeD
#print axioms PairedWords.takeC
#print axioms PairedWords.real_D
#print axioms PairedWords.real_C
#print axioms PairedWords.weight_create
#print axioms PairedWords.weight_remove
#print axioms PairedWords.weight_skew

end PairedWords
end
