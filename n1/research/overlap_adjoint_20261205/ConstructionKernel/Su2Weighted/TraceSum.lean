import Su2Weighted.Trace

/-! Closure of the full dual trace bound under norm-convergent series with summable budgets, submatrices and products. -/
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

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I J ℂ} {r : ℝ}

theorem trace_fin (s : Finset ℕ) (F : ℕ → Matrix I J ℂ) (b : ℕ → ℝ)
    (h : ∀ k, TraceBound (F k) (b k)) : TraceBound (∑ k ∈ s, F k) (∑ k ∈ s, b k) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact trace_zero
  | @insert k s hk ih => rw [Finset.sum_insert hk,Finset.sum_insert hk]; exact (h k).add ih

def trace_pair (T : Matrix J I ℂ) : Matrix I J ℂ →ₗ[ℂ] ℂ where
  toFun M := (M*T).trace
  map_add' M N := by rw [Matrix.add_mul,Matrix.trace_add]
  map_smul' c M := by rw [Matrix.smul_mul,Matrix.trace_smul]; rfl

theorem trace_series (F : ℕ → Matrix I J ℂ) (b : ℕ → ℝ) (hb : HasSum b r)
    (h : ∀ k, TraceBound (F k) (b k)) : TraceBound (∑' k, F k) r := by
  have hf := Summable.of_norm_bounded _ hb.summable (fun k => (h k).1)
  have hl := hf.hasSum
  constructor
  · exact le_of_tendsto_of_tendsto hl.norm hb
      (Eventually.of_forall fun s => (trace_fin s F b h).1)
  intro T
  exact le_of_tendsto_of_tendsto
    ((trace_pair T).continuous_of_finiteDimensional.continuousAt.tendsto.comp hl).norm
    (hb.mul_const (‖T‖)) (Eventually.of_forall fun s => (trace_fin s F b h).2 T)

omit [DecidableEq I] [DecidableEq J] in
theorem trace_energy (A : Matrix I J ℂ) :
    (A * Aᴴ).trace = ((hilbert A ^ 2 : ℝ) : ℂ) := by
  classical
  rw [hilbert_sq,Matrix.trace_mul_comm,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.ofReal_sum,
    Complex.star_def,Complex.ofReal_pow,Complex.conj_mul']

theorem TraceBound.hs (h : TraceBound A r) : hilbert A ≤ r := by
  have he := h.2 Aᴴ
  rw [trace_energy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    Matrix.l2_opNorm_conjTranspose] at he
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) h.nonneg).mp
  exact he.trans (by rw [sq r]; exact mul_le_mul_of_nonneg_left h.1 h.nonneg)

theorem TraceBound.restrict [Nonempty I] [Nonempty J] (h : TraceBound A r)
    (X : Finset I) (Y : Finset J) : TraceBound (cut X Y A) r := by
  apply ((h.left (project X)).right (project Y)).mono
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) h.nonneg) (project_bound _)).trans
    (mul_le_of_le_one_left h.nonneg (project_bound _))

end XuGap.Su2Construction.Weighted
end
