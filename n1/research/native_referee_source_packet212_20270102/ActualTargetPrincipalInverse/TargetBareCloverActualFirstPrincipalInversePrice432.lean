import TargetBareCloverActualFirstPrincipalMatrix432

/-! The same actual finite first principal exterior matrix, true inverse
and before-period absolute row/column price. No supplied inverse of a
fitted first interacting matrix and no assumed perturbation smallness. -/
namespace TargetBareClover
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped BigOperators Classical
noncomputable section
variable (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
variable (hm:1≤s.J-1)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
variable (hodd:∀x∈s::tail,x.L%2=1)

theorem actualFirstOddScaleInverse432 :
    (actualFirstOddScale432 s)⁻¹=-(8*(s.L:ℂ)^3*(Real.sqrt (s.L:ℝ):ℂ)):=by
  have hL:(s.L:ℂ)≠0:=by exact_mod_cast s.hL.ne'
  have hR:0<(s.L:ℝ):=by exact_mod_cast s.hL
  have hsq:((Real.sqrt (s.L:ℝ):ℝ):ℂ)^2=(s.L:ℂ):=by
    exact_mod_cast Real.sq_sqrt hR.le
  apply inv_eq_of_mul_eq_one_right
  unfold actualFirstOddScale432 actualFirstSpinPhysicalConstant432
  push_cast
  calc
    _=((Real.sqrt (s.L:ℝ):ℂ)^2)/(s.L:ℂ):=by field_simp [hL] <;> ring
    _=1:=by rw [hsq,div_self hL]

theorem actualFirstPrincipalDiagInvPrice432 (l:ActualFirstPrincipalLabel432):
    ‖(actualFirstPrincipalDiag432 s l)⁻¹‖ ≤ 8*(s.L:ℝ)^4:=by
  have hR:1≤(s.L:ℝ):=by exact_mod_cast s.hL
  cases l with
  | inl _=>
    simp only [actualFirstPrincipalDiag432,inv_inv,norm_pow,Complex.norm_natCast]
    calc
      _≤(s.L:ℝ)^3*(s.L:ℝ):=le_mul_of_one_le_right (by positivity) hR
      _≤8*(s.L:ℝ)^4:=by
        rw [←pow_succ]
        change (s.L:ℝ)^4 ≤ 8*(s.L:ℝ)^4
        have h:(0:ℝ)≤(s.L:ℝ)^4:=by positivity
        linarith
  | inr _=>
    rw [actualFirstPrincipalDiag432,actualFirstOddScaleInverse432]
    simp only [norm_neg,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
    have hs:Real.sqrt (s.L:ℝ)≤(s.L:ℝ):=Real.sqrt_le_self_iff.mpr (Or.inr hR)
    calc
      _≤8*(s.L:ℝ)^3*(s.L:ℝ):=mul_le_mul_of_nonneg_left hs (by positivity)
      _=_:=by ring

include hm hAd hodd in
theorem actualFirstPrincipalReadMatrixInverse432 (r:HistAlias s.L):
    (actualFirstPrincipalReadMatrix432 s tail r)⁻¹=
      Matrix.diagonal (fun l=>(actualFirstPrincipalDiag432 s l)⁻¹):=by
  classical
  rw [actualFirstPrincipalReadMatrixDiag432 s tail hm hAd hodd]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases e:i=j
  · subst j
    simp [actualFirstPrincipalDiagNonzero432]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,e]

include hm hAd hodd in
theorem actualFirstPrincipalReadMatrixRowsCols432 (r:HistAlias s.L)
    (i:ActualFirstPrincipalLabel432):
    (∑j, ‖((actualFirstPrincipalReadMatrix432 s tail r)⁻¹) i j‖)≤8*(s.L:ℝ)^4 ∧
    (∑j, ‖((actualFirstPrincipalReadMatrix432 s tail r)⁻¹) j i‖)≤8*(s.L:ℝ)^4:=by
  classical
  rw [actualFirstPrincipalReadMatrixInverse432 s tail hm hAd hodd]
  constructor
  · rw [Finset.sum_eq_single i]
    · simpa using actualFirstPrincipalDiagInvPrice432 s i
    · intro j _ hj;simp [Matrix.diagonal_apply,Ne.symm hj]
    · simp
  · rw [Finset.sum_eq_single i]
    · simpa using actualFirstPrincipalDiagInvPrice432 s i
    · intro j _ hj;simp [Matrix.diagonal_apply,hj]
    · simp
end
end TargetBareClover
#print axioms TargetBareClover.actualFirstOddScaleInverse432
#print axioms TargetBareClover.actualFirstPrincipalReadMatrixInverse432
#print axioms TargetBareClover.actualFirstPrincipalReadMatrixRowsCols432
