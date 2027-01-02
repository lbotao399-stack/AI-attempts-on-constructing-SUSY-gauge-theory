import Su2Weighted.Hilbert
import Su2Weighted.Inverse

/-! The trace-ideal estimate uses the full dual operator ball, including rectangular test operators. The bound also records the operator norm. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

theorem transpose_le (A : Matrix I J ℂ) : ‖Aᵀ‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := Joint.row_unitary_bound A (fun i => v i)
  rw [← Matrix.mulVec_transpose] at h
  exact h

theorem transpose_norm (A : Matrix I J ℂ) : ‖Aᵀ‖ = ‖A‖ :=
  le_antisymm (transpose_le _) (by simpa using transpose_le Aᵀ)

def TraceBound (A : Matrix I J ℂ) (r : ℝ) : Prop :=
  ‖A‖ ≤ r ∧ ∀ T : Matrix J I ℂ, ‖(A*T).trace‖ ≤ r * ‖T‖

variable {A B : Matrix I J ℂ} {r s : ℝ}

theorem TraceBound.nonneg (h : TraceBound A r) : 0 ≤ r := (norm_nonneg _).trans h.1

theorem TraceBound.mono (h : TraceBound A r) (hrs : r ≤ s) : TraceBound A s :=
  ⟨h.1.trans hrs,fun _ => (h.2 _).trans (mul_le_mul_of_nonneg_right hrs (norm_nonneg _))⟩

theorem TraceBound.add (h : TraceBound A r) (k : TraceBound B s) : TraceBound (A+B) (r+s) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.1 k.1),?_⟩
  intro T
  rw [Matrix.add_mul,Matrix.trace_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 _) (k.2 _))

theorem trace_zero : TraceBound (0 : Matrix I J ℂ) 0 := by
  simp [TraceBound]

theorem TraceBound.scale (h : TraceBound A r) (z : ℂ) : TraceBound (z • A) (‖z‖ * r) := by
  refine ⟨by rw [norm_smul]; exact mul_le_mul_of_nonneg_left h.1 (norm_nonneg _),?_⟩
  intro T
  rw [Matrix.smul_mul,Matrix.trace_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.2 _) (norm_nonneg _)

theorem TraceBound.neg (h : TraceBound A r) : TraceBound (-A) r := by
  simpa using h.scale (-1)

theorem TraceBound.left (h : TraceBound A r) (X : Matrix K I ℂ) : TraceBound (X*A) (‖X‖ * r) := by
  refine ⟨(Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _)),?_⟩
  intro T
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
  exact (h.2 (T*X)).trans ((mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) h.nonneg).trans_eq
    (by ring))

theorem TraceBound.right (h : TraceBound A r) (X : Matrix J K ℂ) : TraceBound (A*X) (r * ‖X‖) := by
  refine ⟨(Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right h.1 (norm_nonneg _)),?_⟩
  intro T
  rw [Matrix.mul_assoc,mul_assoc]
  exact (h.2 _).trans (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) h.nonneg)

theorem TraceBound.swap (h : TraceBound A r) : TraceBound Aᵀ r := by
  refine ⟨(transpose_norm _).le.trans h.1,?_⟩
  intro T
  have ht := h.2 Tᵀ
  rwa [← Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.trace_mul_comm,transpose_norm] at ht

end XuGap.Su2Construction.Weighted
end
