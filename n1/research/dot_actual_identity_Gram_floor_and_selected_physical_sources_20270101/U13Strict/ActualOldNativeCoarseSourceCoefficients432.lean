import ActualOldNativeCoarseBoxOwner432
import ActualOldNativeInputSplitMismatch432

/-! Actual (10.14) coarse-valued source. The intermediate doubled coarse
row uses the native compact plaquette curvature on its literal
orientation, and the transported ell paths on their actual indices.
No pointwise arbitrary e_i magnitude hypothesis. -/
namespace XuGap.ActualAffectedNativeCoarseSource851
open ActualPhysicalRowsBuild851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualSixPhysicalRows851 ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def coarseCoef (z:C×Fin 3)(p:CC C):ℝ:=
  if p.2.1=0 then if z=(p.1,p.2.2) then Real.sqrt X.cdc else 0
  else X.ellc (p.1,p.2.2) z

omit [Fintype B] [Fintype K] [DecidableEq F] in
theorem actualCoarseVectorIdentity (p:CC C):
    X.eval.coarse p=∑ z:C×Fin 3,coarseCoef X z p*curvature (X.coarseGroup z.1) z.2:=by
  classical
  unfold Input.eval physicalRows coarseCoef
  dsimp only
  by_cases h:p.2.1=0
  · rw [if_pos h]
    simp only [if_pos h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,faceK,Input.coarseGroup]
  · rw [if_neg h]
    simp only [if_neg h,Matrix.mulVec,dotProduct,faceK,Input.coarseGroup]

omit [Fintype B] [Fintype K] [DecidableEq F] in
theorem actualCoarseSource (p:CC C):
    |X.eval.coarse p|≤∑ z:C×Fin 3,|coarseCoef X z p| * chord (X.coarseGroup z.1):=by
  rw [actualCoarseVectorIdentity X p]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro z _
  rw [abs_mul]
  have hc:=Step17Source.Occupied.Marked.actualOldNativeSmallCurvatureAbs432 (chord (X.coarseGroup z.1)) (Real.sqrt_nonneg _) (X.coarseGroup z.1) z.2
  simp [Step17Source.Occupied.Marked.actualOldNativeSmallCurvature432] at hc
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq F] [NeZero n] [NeZero m] in
theorem coarseCoefRow (p:CC C)(Lcap:ℝ)(hell:∀ q:C,∀ c:Fin 3,∑ z:C×Fin 3,|X.ellc (q,c) z|≤Lcap):
    ∑ z:C×Fin 3,|coarseCoef X z p|≤max (Real.sqrt X.cdc) Lcap:=by
  classical
  unfold coarseCoef
  by_cases h:p.2.1=0
  · simp only [if_pos h,apply_ite abs,abs_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact le_max_left _ _
  · simp only [if_neg h]
    exact (hell p.1 p.2.2).trans (le_max_right _ _)

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq F] [NeZero n] [NeZero m] in
theorem coarseCoefColumn (z:C×Fin 3)(Lcol:ℝ)(hell:∀ z:C×Fin 3,∑ p:C×Fin 3,|X.ellc p z|≤Lcol):
    ∑ p:CC C,|coarseCoef X z p|≤Real.sqrt X.cdc+Lcol:=by
  classical
  unfold coarseCoef
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,show (1:Fin 2)≠0 by decide,if_false,if_true]
  simp only [apply_ite abs,abs_zero,abs_of_nonneg (Real.sqrt_nonneg _),Finset.sum_add_distrib]
  have he:(∑ p:C,∑ c:Fin 3,if z=(p,c) then Real.sqrt X.cdc else 0)=Real.sqrt X.cdc:=by
    rcases z with ⟨x,a⟩
    simp [Prod.mk.injEq,ite_and]
  rw [he]
  apply add_le_add_right
  simpa only [Fintype.sum_prod_type] using hell z

end
end XuGap.ActualAffectedNativeCoarseSource851
#print axioms XuGap.ActualAffectedNativeCoarseSource851.actualCoarseVectorIdentity
#print axioms XuGap.ActualAffectedNativeCoarseSource851.actualCoarseSource
#print axioms XuGap.ActualAffectedNativeCoarseSource851.coarseCoefRow
#print axioms XuGap.ActualAffectedNativeCoarseSource851.coarseCoefColumn

