import Su2Weighted.Distance

/-! Rectangular restrictions to finite slot sets. Both indicator projections have norm at most one. -/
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

def project (X : Finset I) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if i ∈ X then 1 else 0)

def cut (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ) : Matrix I J ℂ :=
  project X * A * project Y

theorem cut_entry (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ) (i j) :
    cut X Y A i j = if i ∈ X ∧ j ∈ Y then A i j else 0 := by
  rw [cut,project,project,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ Y <;> simp [hi,hj]

theorem cut_conj (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ) :
    (cut X Y A)ᴴ = cut Y X Aᴴ := by
  ext i j
  by_cases hi : i ∈ Y <;> by_cases hj : j ∈ X <;> simp [cut_entry,hi,hj]

theorem cut_weight (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ)
    (f : I → ℝ) (g : J → ℝ) {a : ℝ} (ha : ∀ i ∈ X, f i = a) (hb : ∀ j ∈ Y, g j = 0) :
    cut X Y A = (Real.exp (-a):ℂ) • cut X Y (weight f g A) := by
  ext i j
  rw [Matrix.smul_apply,cut_entry,cut_entry,entry,smul_eq_mul]
  split
  next h =>
    rw [ha _ h.1,hb _ h.2,sub_zero,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,
      neg_add_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [mul_zero]

theorem project_bound [Nonempty I] (X : Finset I) : ‖project X‖ ≤ 1 := by
  apply ActualU1MatrixSpectralU01.diagonal_norm_le _ _ (by norm_num)
  intro i
  split <;> simp

variable [Nonempty I] [Nonempty J]

theorem cut_bound (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ) :
    ‖cut X Y A‖ ≤ ‖A‖ := by
  unfold cut
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (project_bound _)).trans
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (project_bound _))

theorem cut_decay (X : Finset I) (Y : Finset J) (A : Matrix I J ℂ)
    (f : I → ℝ) (g : J → ℝ) {a : ℝ} (ha : ∀ i ∈ X, f i = a) (hb : ∀ j ∈ Y, g j = 0)
    {K : ℝ} (h : ‖weight f g A‖ ≤ K) : ‖cut X Y A‖ ≤ K * Real.exp (-a) := by
  rw [cut_weight X Y A f g ha hb,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),mul_comm]
  exact mul_le_mul_of_nonneg_right ((cut_bound _ _ _).trans h) (Real.exp_pos _).le

end XuGap.Su2Construction.Weighted
end
