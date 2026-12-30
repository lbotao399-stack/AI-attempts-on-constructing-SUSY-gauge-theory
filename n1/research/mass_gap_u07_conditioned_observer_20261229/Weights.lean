import PairObserver.Radial
import PairObserver.Circle

/-! The norm of a real weight in an orthogonal resolution, compared to the exact fine kinetic energy. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
variable (E : Resolution ι σ) (A : Matrix ι ι ℂ) (x y : vec ι)
variable {f c : σ → ℝ} {u : ℝ}

omit [DecidableEq ι] in
theorem scalar_norm (r : ℝ) (hr : 0 ≤ r) :
    ‖(r:ℂ) • x‖^2 = r^2 * ‖x‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_pow]

theorem diagonal_norm (hf : ∀ i, 0 ≤ f i) :
    ‖act (diagonal E f) x‖^2 = ∑ i, f i ^ 2 * ‖act (E.P i) x‖^2 := by
  rw [← E.pythagoras (act _ x)]
  refine sum_congr rfl fun i _ => ?_
  rw [← compose,diagonal_comm,diagonal_right,scaled_action,scalar_norm _ _ (hf i)]

theorem operator_test (hu : 0 ≤ u) (h : ∀ x, ‖act A x‖^2 ≤ u^2 * ‖x‖^2) : ‖A‖ ≤ u := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hu
  intro v
  change ‖act A v‖ ≤ u * ‖v‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact h v

theorem diagonal_norm_le (hf : ∀ i, 0 ≤ f i) (ht : ∀ i, f i ≤ 1) :
    ‖diagonal E f‖ ≤ 1 := by
  apply operator_test _ zero_le_one
  intro v
  rw [diagonal_norm E v hf,one_pow,one_mul,← E.pythagoras v]
  refine sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  exact pow_le_one₀ (hf i) (ht i)

theorem complement (f : σ → ℝ) :
    diagonal E (fun i => 1 - f i) = 1 - diagonal E f := by
  simp only [diagonal, Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
    sum_sub_distrib,E.whole]

theorem multiplier (K : Matrix ι ι ℂ) (h : ∀ i, E.P i * K = K * E.P i)
    (f : σ → ℝ) : diagonal E f * K = K * diagonal E f := by
  simp only [diagonal,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,h]

theorem spectral_comparison
    (d : ∀ i, ‖act A (act (E.P i) x)‖^2 = c i ^ 2 * ‖act (E.P i) x‖^2)
    (g : ∀ i, E.P i * A = A * E.P i)
    (hf : ∀ i, 0 ≤ f i) (hc : ∀ i, f i ≤ u * c i) :
    ‖act (diagonal E f) x‖^2 ≤ u^2 * ‖act A x‖^2 := by
  rw [diagonal_norm E x hf,← E.pythagoras (act A x),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← compose,g,compose,d,← mul_assoc,← mul_pow u]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf i) (hc i) 2) (sq_nonneg _)

#print axioms PairObserver.scalar_norm
#print axioms PairObserver.diagonal_norm
#print axioms PairObserver.operator_test
#print axioms PairObserver.diagonal_norm_le
#print axioms PairObserver.complement
#print axioms PairObserver.multiplier
#print axioms PairObserver.spectral_comparison

end PairObserver
end
