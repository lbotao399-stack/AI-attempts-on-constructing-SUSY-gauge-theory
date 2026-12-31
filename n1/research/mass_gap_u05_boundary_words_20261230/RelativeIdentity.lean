import BoundaryWords.FrameError
import BoundaryWords.PairRadius

/-! Each source reading factors through the reference vacuum, including when the massless vacuum vanishes. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}

theorem value_congr {N : ℕ} (M T : Kernel N) (w : Fin k → Fin N) :
    T.det * value M w = rowsEval (Tᵀ*M*T) T w := by
  have e (i : Fin k) : basisRow (w i) ᵥ* T = T (w i) := by
    funext j
    simp [Matrix.vecMul,dotProduct,basisRow,ite_mul]
  rw [value,← XuGap.ActualU2SourceRank.orderedWord_all_rank_congr]
  simp only [Function.comp_apply,e,rowsEval]

theorem framed (U : Config n) (m : ℝ) (S : Op n) (w : Fin k → Slot n) :
    (orderedMatrix (frame U m)).det * source S w =
      rowsEval (transformed U m S) (orderedMatrix (frame U m)) (slotOrder n ∘ w) := by
  haveI := slot_nonzero n
  rw [source_value,value_congr,transformed,rowsEval,rowsEval,ordered_skewPart,conjugated,
    ← ordered_transpose,← ordered_mul,← ordered_mul]

theorem relative_source (he : Even n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (S : Op n) (w : Fin k → Slot n) :
    source S w = vacuum U m *
      rowsEval (transformed U m S) (orderedMatrix (frame U m)) (slotOrder n ∘ w) := by
  rw [← framed,← mul_assoc,mul_comm (vacuum U m),frame_orientation he h p b,one_mul]

#print axioms BoundaryWords.value_congr
#print axioms BoundaryWords.framed
#print axioms BoundaryWords.relative_source

end BoundaryWords
end
