import PairedWords.Roll

/-! The antiperiodic spin sign is transported along every forward edge, including both cuts. -/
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


variable [NeZero n]

theorem roll_advance (h : EvenBox n) (a μ : Fin 4) (x : Site n) :
    roll h a (advance x μ) = advance (roll h a x) μ := by
  have := h.twice
  apply by_coord
  intro ν
  by_cases e : μ = ν
  · subst ν
    apply Fin.ext
    rw [forward_val,coord_roll,coord_roll]
    split
    · simp only [half,forward_val]
      split_ifs <;> omega
    · rw [forward_val]
  · rw [advance_coord_other _ _ _ e,coord_roll,advance_coord_other _ _ _ e,coord_roll]

def sheet (a : Fin 4) (x : Site n) : ℂ := if low a x then 1 else -1

omit [NeZero n] in
theorem sheet_real (a : Fin 4) (x : Site n) : conj (sheet a x) = sheet a x := by
  unfold sheet
  split <;> simp

omit [NeZero n] in
theorem sheet_unit (a : Fin 4) (x : Site n) : sheet a x * sheet a x = 1 := by
  unfold sheet
  split <;> simp

theorem roll_spin (h : EvenBox n) (a μ : Fin 4) (x : Site n) :
    sheet a x * sheet a (advance x μ) * spinSeam (roll h a x) μ = spinSeam x μ := by
  by_cases e : μ = a
  · subst μ
    have := h.twice
    simp only [sheet,low,spinSeam,coord_roll,ite_true,half,forward_val]
    split_ifs <;> first | omega | norm_num
  · have es : sheet a (advance x μ) = sheet a x := by
      simp only [sheet,low,advance_coord_other _ _ _ e]
    rw [es,sheet_unit,one_mul]
    simp [spinSeam,coord_roll,Ne.symm e]

#print axioms PairedWords.roll_advance
#print axioms PairedWords.sheet
#print axioms PairedWords.sheet_real
#print axioms PairedWords.sheet_unit
#print axioms PairedWords.roll_spin

end PairedWords
end
