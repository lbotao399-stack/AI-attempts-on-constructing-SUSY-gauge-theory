import OriginalActualAffectedCoarseBoxPrice851
import OriginalActualOwnerAnchorCount851
import OriginalActualGeneratedSeedGeometry851
import Mathlib.Tactic

/-! Original Lemma10.1 comparison Box overlap is fixed in COARSE
units. The true projected fine seed anchor and oriented coarse face
roster give the strong-source column price O_J(L^-2), not a
volume-dependent number or a second independent Box column cap. -/
namespace XuGap.ActualCoarseBoxColumnCount851
open ActualPhysicalRowPriceBinding851 ActualAffectedCoarseBoxPrice851
 ActualOwnerAnchorCount851 ActualNativeFaceSelectorBall851 ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq B][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def nativeCoarseAnchor (q:C):NativeSite m:=toNativeSite (X.cx q)

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq B] [NeZero n] in
theorem actualFineBoxColumnCount (box:C→Finset F)(k radius:ℝ)(L:ℕ)(p:F)(hk:0≤k)(hR:0≤radius)
    (hinj:Function.Injective (fun q:C=>(nativeCoarseAnchor X q,(X.cμ q,X.cν q))))
    (hbox:∀ q:C,p∈box q→(nativeSupDist (nativeCenteredParent (m:=m) L (X.fx p)) (nativeCoarseAnchor X q):ℝ)≤radius):
    ∑ z:C×Fin 3,|fineBoxCoef box k p z|≤3*k*(256*(1+radius)^4):=by
  classical
  let A:Finset C:=Finset.univ.filter (fun q=>p∈box q)
  have hcount:(A.card:ℝ)≤256*(1+radius)^4:=
    actualAnchorOwnedCount ({p}:Finset F) (fun p=>nativeCenteredParent (m:=m) L (X.fx p))
      A (nativeCoarseAnchor X) (fun q=>(X.cμ q,X.cν q)) hinj radius hR
      (fun q hq=>⟨p,Finset.mem_singleton_self _,hbox q (Finset.mem_filter.mp hq).2⟩)
    |>.trans (by simp)
  have hs:(∑ z:C×Fin 3,|fineBoxCoef box k p z|)=3*k*(A.card:ℝ):=by
    simp only [fineBoxCoef,Fintype.sum_prod_type,apply_ite abs,abs_of_nonneg hk,abs_zero]
    calc
      _=∑ q:C,if p∈box q then 3*k else 0:=by
        apply Finset.sum_congr rfl
        intro q _
        by_cases h:p∈box q <;> simp [h,Finset.sum_const,nsmul_eq_mul]
      _=∑ q∈A,3*k:=by simp only [A,Finset.sum_filter]
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]; ring
  rw [hs]
  exact mul_le_mul_of_nonneg_left hcount (by positivity)

omit [Fintype F] [Fintype B] [Fintype K] [DecidableEq F] [NeZero n] in
theorem actualNoiseBoxColumnCount (bd:C→Finset B)(radius:ℝ)(b:B)(hR:0≤radius)
    (hinj:Function.Injective (fun q:C=>(nativeCoarseAnchor X q,(X.cμ q,X.cν q))))
    (hbd:∀ q:C,b∈bd q→(nativeSupDist (toNativeSite (X.bond b).1) (nativeCoarseAnchor X q):ℝ)≤radius):
    ∑ z:C×Fin 3,|noiseBoxCoef bd b z|≤3*(256*(1+radius)^4):=by
  classical
  let A:Finset C:=Finset.univ.filter (fun q=>b∈bd q)
  have hcount:(A.card:ℝ)≤256*(1+radius)^4:=
    actualAnchorOwnedCount ({b}:Finset B) (fun b=>toNativeSite (X.bond b).1)
      A (nativeCoarseAnchor X) (fun q=>(X.cμ q,X.cν q)) hinj radius hR
      (fun q hq=>⟨b,Finset.mem_singleton_self _,hbd q (Finset.mem_filter.mp hq).2⟩)
    |>.trans (by simp)
  have hs:(∑ z:C×Fin 3,|noiseBoxCoef bd b z|)=3*(A.card:ℝ):=by
    simp only [noiseBoxCoef,Fintype.sum_prod_type,apply_ite abs,abs_one,abs_zero]
    calc
      _=∑ q:C,if b∈bd q then (3:ℝ) else 0:=by
        apply Finset.sum_congr rfl
        intro q _
        by_cases h:b∈bd q <;> simp [h,Finset.sum_const,nsmul_eq_mul]
      _=∑ q∈A,(3:ℝ):=by simp only [A,Finset.sum_filter]
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]; ring
  rw [hs]
  exact mul_le_mul_of_nonneg_left hcount (by norm_num)

end
end XuGap.ActualCoarseBoxColumnCount851
#print axioms XuGap.ActualCoarseBoxColumnCount851.actualFineBoxColumnCount
#print axioms XuGap.ActualCoarseBoxColumnCount851.actualNoiseBoxColumnCount
