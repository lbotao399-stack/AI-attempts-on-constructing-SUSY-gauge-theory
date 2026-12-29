import Mathlib

/-! Actual occupied rectangular (4) and curved transfer §3:
positive quaternionic line lam has lam² = det of SAME actual compressed
Hermitian Gram Z. Bound the actual scalar log via this determinant,
not via a physical vacuum pairing. -/
noncomputable section
namespace XuGap.ActualU03PairedGramLog948
open scoped BigOperators
open Matrix
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem actual_gram_log (Z:Matrix I I ℂ) (hZ:Z.IsHermitian)
    (lam l u:ℝ) (hlam:0<lam) (hl:0<l) (hu:0<u)
    (hdet:(lam:ℂ)*(lam:ℂ)=det Z)
    (hlo:∀ i,l≤hZ.eigenvalues i) (hhi:∀ i,hZ.eigenvalues i≤u) :
    |Real.log lam|≤(Fintype.card I:ℝ)*(|Real.log l|+|Real.log u|)/2 := by
  have hp (i:I) :0<hZ.eigenvalues i:=hl.trans_le (hlo i)
  have he : (lam:ℂ)*(lam:ℂ)=(∏ i,hZ.eigenvalues i:ℝ) := by
    rw [hdet,hZ.det_eq_prod_eigenvalues]
    push_cast
    rfl
  have he' : lam*lam=∏ i,hZ.eigenvalues i := by exact_mod_cast he
  have hlog : 2*Real.log lam=∑ i,Real.log (hZ.eigenvalues i) := by
    rw [←Real.log_prod _ _ (fun i _=>ne_of_gt (hp i)),←he',
        Real.log_mul hlam.ne' hlam.ne']
    ring
  have each (i:I) : |Real.log (hZ.eigenvalues i)|≤|Real.log l|+|Real.log u| := by
    have lo:=Real.strictMonoOn_log.monotoneOn hl (hp i) (hlo i)
    have hi:=Real.strictMonoOn_log.monotoneOn (hp i) hu (hhi i)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log l),le_abs_self (Real.log u),
      abs_nonneg (Real.log l),abs_nonneg (Real.log u)]
  have hsum : |∑ i,Real.log (hZ.eigenvalues i)|≤(Fintype.card I:ℝ)*(|Real.log l|+|Real.log u|) := calc
    _≤∑ i,|Real.log (hZ.eigenvalues i)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _ : I,(|Real.log l|+|Real.log u|):=Finset.sum_le_sum (fun i _=>each i)
    _=_:=by simp [nsmul_eq_mul]; ring
  rw [←hlog,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at hsum
  linarith

end XuGap.ActualU03PairedGramLog948
end

#print axioms XuGap.ActualU03PairedGramLog948.actual_gram_log
