import ThermalWords.Partition
import ThermalWords.Filling

/-! The square of the positive normalization is det(1+exp(2uH)). The proof only takes logarithms of positive real factors. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {H : Op n} (h : H.IsHermitian)

omit [NeZero n] in
theorem det_spec (d : Slot n → ℝ) :
    (spec h.eigenvectorUnitary.val d).det = ((∏ i, d i : ℝ) : ℂ) := by
  let V := h.eigenvectorUnitary.val
  have hv : star V * V = 1 := h.eigenvectorUnitary.property.1
  change (V * _ * star V).det = _
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ (star V).det,← mul_assoc,← Matrix.det_mul,
    hv,Matrix.det_one,one_mul,Matrix.det_diagonal,Complex.ofReal_prod]

omit [NeZero n] in
theorem partition_square (u : ℝ) :
    partition h u ^ 2 = ∏ i, (Real.exp (2*u*h.eigenvalues i) + 1) := by
  rw [partition,Real.exp_sum,← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [halfLog,pow_two,← Real.exp_add,add_halves]
  exact Real.exp_log (by positivity)

theorem partition_det (u : ℝ) :
    (transfer H u + 1).det = ((partition h u ^ 2:ℝ):ℂ) := by
  rw [transfer_spec h,← spec_one _ h.eigenvectorUnitary.property.2,← spec_add,
    det_spec h,partition_square]
  rfl

theorem partition_sqrt (u : ℝ) :
    partition h u = Real.sqrt (transfer H u + 1).det.re := by
  rw [partition_det h,Complex.ofReal_re,Real.sqrt_sq (partition_pos h u).le]

#print axioms ThermalWords.det_spec
#print axioms ThermalWords.partition_square
#print axioms ThermalWords.partition_det
#print axioms ThermalWords.partition_sqrt

end ThermalWords
end
