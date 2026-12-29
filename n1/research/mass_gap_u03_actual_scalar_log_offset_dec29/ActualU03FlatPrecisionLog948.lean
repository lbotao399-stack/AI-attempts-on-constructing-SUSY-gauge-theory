import Mathlib

/-! The same actual flat cut precision A^flat of November (11.3)
has fixed-L positive spectral bounds. Its log determinant price
counts all inactive identity slots and active axes, not volume twice. -/
noncomputable section
namespace XuGap.ActualU03FlatPrecisionLog948
open scoped BigOperators
open Matrix
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem actual_precision_log (A : Matrix I I ℝ) (hA : A.IsHermitian)
    (l u : ℝ) (hl:0<l) (hu:0<u)
    (hlo:∀ i,l≤hA.eigenvalues i) (hhi:∀ i,hA.eigenvalues i≤u) :
    |Real.log (det A)|≤(Fintype.card I:ℝ)*(|Real.log l|+|Real.log u|) := by
  have hp (i:I) : 0<hA.eigenvalues i := hl.trans_le (hlo i)
  have e : det A=∏ i,hA.eigenvalues i := by
    simpa using hA.det_eq_prod_eigenvalues
  rw [e,Real.log_prod _ _ (fun i _=>ne_of_gt (hp i))]
  have each (i:I) : |Real.log (hA.eigenvalues i)|≤|Real.log l|+|Real.log u| := by
    have lo := Real.strictMonoOn_log.monotoneOn hl (hp i) (hlo i)
    have hi := Real.strictMonoOn_log.monotoneOn (hp i) hu (hhi i)
    have hlo' := neg_abs_le (Real.log l)
    have hhi' := le_abs_self (Real.log u)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (Real.log l),abs_nonneg (Real.log u)]
  calc
    _ ≤ ∑ i,|Real.log (hA.eigenvalues i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I,(|Real.log l|+|Real.log u|) := Finset.sum_le_sum (fun i _=>each i)
    _ = _ := by simp [nsmul_eq_mul]; ring

end XuGap.ActualU03FlatPrecisionLog948
end

#print axioms XuGap.ActualU03FlatPrecisionLog948.actual_precision_log
