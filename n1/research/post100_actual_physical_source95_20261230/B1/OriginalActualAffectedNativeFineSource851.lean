import OriginalActualPhysicalRowsBuild851
import OriginalActualPhysicalRowPriceBinding851
import OriginalActualAffectedComposedTransport851

/-! Actual (10.14) fine-valued source. The intermediate doubled fine
row uses the native compact plaquette curvature on its literal
orientation, and the transported ell paths on their actual indices.
No pointwise arbitrary e_i magnitude hypothesis. -/
namespace XuGap.ActualAffectedNativeFineSource851
open ActualPhysicalRowsBuild851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualAffectedComposedTransport851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def fineCoef (z:F×Fin 3)(p:FC F):ℝ:=
  if p.2.1=0 then if z=(p.1,p.2.2) then Real.sqrt X.cd else 0
  else X.ell (p.1,p.2.2) z

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem actualFineVectorIdentity (p:FC F):
    X.eval.fine p=∑ z:F×Fin 3,fineCoef X z p*curvature (X.fineGroup z.1) z.2:=by
  classical
  unfold Input.eval physicalRows fineCoef
  dsimp only
  by_cases h:p.2.1=0
  · rw [if_pos h]
    simp only [if_pos h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,faceK,Input.fineGroup]
  · rw [if_neg h]
    simp only [if_neg h,Matrix.mulVec,dotProduct,faceK,Input.fineGroup]

omit [Fintype B] [Fintype K] [DecidableEq C] in
theorem actualFineSource (p:FC F):
    |X.eval.fine p|≤∑ z:F×Fin 3,|fineCoef X z p| * chord (X.fineGroup z.1):=by
  rw [actualFineVectorIdentity X p]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro z _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (curvatureAbs (X.fineGroup z.1) z.2) (abs_nonneg _)

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero n] [NeZero m] in
theorem fineCoefRow (p:FC F)(Lcap:ℝ)(hell:∀ q:F,∀ c:Fin 3,∑ z:F×Fin 3,|X.ell (q,c) z|≤Lcap):
    ∑ z:F×Fin 3,|fineCoef X z p|≤max (Real.sqrt X.cd) Lcap:=by
  classical
  unfold fineCoef
  by_cases h:p.2.1=0
  · simp only [if_pos h,apply_ite abs,abs_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_max_left _ _
  · simp only [if_neg h]
    exact (hell p.1 p.2.2).trans (le_max_right _ _)

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero n] [NeZero m] in
theorem fineCoefColumn (z:F×Fin 3)(Lcol:ℝ)(hell:∀ z:F×Fin 3,∑ p:F×Fin 3,|X.ell p z|≤Lcol):
    ∑ p:FC F,|fineCoef X z p|≤Real.sqrt X.cd+Lcol:=by
  classical
  unfold fineCoef
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,show (1:Fin 2)≠0 by decide,if_false,if_true]
  simp only [apply_ite abs,abs_zero,abs_of_nonneg (Real.sqrt_nonneg _),Finset.sum_add_distrib]
  have he:(∑ p:F,∑ c:Fin 3,if z=(p,c) then Real.sqrt X.cd else 0)=Real.sqrt X.cd:=by
    rcases z with ⟨x,a⟩
    simp [Prod.mk.injEq,ite_and]
  rw [he]
  apply add_le_add_right
  simpa only [Fintype.sum_prod_type] using hell z

end
end XuGap.ActualAffectedNativeFineSource851
#print axioms XuGap.ActualAffectedNativeFineSource851.actualFineVectorIdentity
#print axioms XuGap.ActualAffectedNativeFineSource851.actualFineSource
#print axioms XuGap.ActualAffectedNativeFineSource851.fineCoefRow
#print axioms XuGap.ActualAffectedNativeFineSource851.fineCoefColumn
