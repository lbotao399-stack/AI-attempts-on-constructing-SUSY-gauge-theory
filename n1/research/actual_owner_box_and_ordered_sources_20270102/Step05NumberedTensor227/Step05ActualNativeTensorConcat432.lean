import Step05ActualNativeTensorSameRootProduct432
import Step05ActualNativeTensorPinnedSubstitution432
import Step05ActualNativeNumberedTensorForce432

/-! Ordered degree concatenation of two genuine local tensor factors.
Each input coordinate is a numbered occurrence; Fin (k+l) is exactly
the product of the left and right slot rosters, not distinct labels.
This permits the physical Wilson/ell and inherited curvature products
without extra combinatorial multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I X:Type}[Fintype R][Fintype I][DecidableEq I][PseudoMetricSpace X]
variable {k l:ℕ}

def rawTopNativeTensorSplitEquiv432:(Fin (k+l)→I)≃((Fin k→I)×(Fin l→I)) where
  toFun q:=(fun t=>q (Fin.castAdd l t),fun t=>q (Fin.natAdd k t))
  invFun p:=Fin.addCases p.1 p.2
  left_inv q:=by funext t;refine Fin.addCases ?_ ?_ t <;> intro i <;> simp
  right_inv p:=by ext i <;> simp

def rawTopNativeTensorConcat432(T:R→(Fin k→I)→ℝ)(H:R→(Fin l→I)→ℝ)(r:R)(q:Fin (k+l)→I):ℝ:=
  T r (fun t=>q (Fin.castAdd l t))*H r (fun t=>q (Fin.natAdd k t))

theorem rawTopNativeTensorConcatPolynomial432(T:R→(Fin k→I)→ℝ)(H:R→(Fin l→I)→ℝ)(v:I→ℝ)(r:R):
    (∑q:Fin (k+l)→I,rawTopNativeTensorConcat432 T H r q*∏t:Fin (k+l),v (q t))=
    (∑q:Fin k→I,T r q*∏t:Fin k,v (q t))*(∑q:Fin l→I,H r q*∏t:Fin l,v (q t)):=by
  classical
  have h:=Fintype.sum_equiv (rawTopNativeTensorSplitEquiv432 (I:=I) (k:=k) (l:=l))
    (fun q=>rawTopNativeTensorConcat432 T H r q*∏t:Fin (k+l),v (q t))
    (fun q:(Fin k→I)×(Fin l→I)=>(T r q.1*∏t:Fin k,v (q.1 t))*(H r q.2*∏t:Fin l,v (q.2 t)))
    (fun q=>by unfold rawTopNativeTensorConcat432 rawTopNativeTensorSplitEquiv432;rw [Fin.prod_univ_add];dsimp;ac_rfl)
  rw [h,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  dsimp
  rw [Finset.mul_sum]

theorem rawTopNativeTensorConcatRootCap432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (T:R→(Fin k→I)→ℝ)(H:R→(Fin l→I)→ℝ)(A B:ℝ)(hA:0≤A)(hB:0≤B)
    (hT:∀r,∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q≤A)
    (hH:∀r,∑q:Fin l→I,rawTopNativeTensorRootWeight432 r0 i0 ρ H r q≤B)(r:R):
    (∑q:Fin (k+l)→I,rawTopNativeTensorRootWeight432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) r q)≤A*B:=by
  classical
  have h:=Fintype.sum_equiv (rawTopNativeTensorSplitEquiv432 (I:=I) (k:=k) (l:=l))
    (fun q=>rawTopNativeTensorRootWeight432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) r q)
    (fun q:(Fin k→I)×(Fin l→I)=>rawTopNativeTensorRootWeight432 r0 i0 ρ T r q.1*rawTopNativeTensorRootWeight432 r0 i0 ρ H r q.2)
    (fun q=>by unfold rawTopNativeTensorRootWeight432 rawTopNativeTensorConcat432 rawTopNativeTensorSplitEquiv432;rw [Fin.prod_univ_add,abs_mul];dsimp;ac_rfl)
  rw [h,Fintype.sum_prod_type]
  have he:(∑q:Fin k→I,∑w:Fin l→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q*rawTopNativeTensorRootWeight432 r0 i0 ρ H r w)=
      (∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q)*(∑w:Fin l→I,rawTopNativeTensorRootWeight432 r0 i0 ρ H r w):=by
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  rw [he]
  exact mul_le_mul (hT r) (hH r) (Finset.sum_nonneg fun _ _=>by unfold rawTopNativeTensorRootWeight432;positivity) hA

theorem rawTopNativeTensorConcatPinnedLeft432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (T:R→(Fin k→I)→ℝ)(H:R→(Fin l→I)→ℝ)(A B:ℝ)(hB:0≤B)(s:Fin k)(i:I)
    (hT:rawTopNativePinnedTensorMass432 r0 i0 ρ T s i≤A)
    (hH:∀r,∑q:Fin l→I,rawTopNativeTensorRootWeight432 r0 i0 ρ H r q≤B):
    rawTopNativePinnedTensorMass432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) (Fin.castAdd l s) i≤A*B:=by
  classical
  let W:=rawTopNativeTensorRootWeight432 r0 i0 ρ T
  let V:=rawTopNativeTensorRootWeight432 r0 i0 ρ H
  have h(r:R):(∑q:Fin (k+l)→I,if q (Fin.castAdd l s)=i then
      rawTopNativeTensorRootWeight432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) r q else 0)=
      (∑q:Fin k→I,if q s=i then W r q else 0)*(∑w:Fin l→I,V r w):=by
    have he:=Fintype.sum_equiv (rawTopNativeTensorSplitEquiv432 (I:=I) (k:=k) (l:=l))
      (fun q=>if q (Fin.castAdd l s)=i then rawTopNativeTensorRootWeight432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) r q else 0)
      (fun q:(Fin k→I)×(Fin l→I)=>(if q.1 s=i then W r q.1 else 0)*V r q.2)
      (fun q=>by
        unfold W V rawTopNativeTensorRootWeight432 rawTopNativeTensorConcat432 rawTopNativeTensorSplitEquiv432
        rw [Fin.prod_univ_add,abs_mul]
        by_cases hq:q (Fin.castAdd l s)=i <;>simp [hq] <;>ring)
    rw [he,Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  unfold rawTopNativePinnedTensorMass432 at ⊢ hT
  simp_rw [h]
  calc
    _≤∑r:R,(∑q:Fin k→I,if q s=i then W r q else 0)*B:=by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left (hH r)
      apply Finset.sum_nonneg
      intro q _
      unfold W rawTopNativeTensorRootWeight432
      split <;> positivity
    _=(∑r:R,∑q:Fin k→I,if q s=i then W r q else 0)*B:=by rw [Finset.sum_mul]
    _≤A*B:=mul_le_mul_of_nonneg_right hT hB

theorem rawTopNativeTensorConcatPinnedRight432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (T:R→(Fin k→I)→ℝ)(H:R→(Fin l→I)→ℝ)(A B:ℝ)(hA:0≤A)(s:Fin l)(i:I)
    (hT:∀r,∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q≤A)
    (hH:rawTopNativePinnedTensorMass432 r0 i0 ρ H s i≤B):
    rawTopNativePinnedTensorMass432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) (Fin.natAdd k s) i≤A*B:=by
  classical
  let W:=rawTopNativeTensorRootWeight432 r0 i0 ρ T
  let V:=rawTopNativeTensorRootWeight432 r0 i0 ρ H
  have h(r:R):(∑q:Fin (k+l)→I,if q (Fin.natAdd k s)=i then
      rawTopNativeTensorRootWeight432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) r q else 0)=
      (∑q:Fin k→I,W r q)*(∑w:Fin l→I,if w s=i then V r w else 0):=by
    have he:=Fintype.sum_equiv (rawTopNativeTensorSplitEquiv432 (I:=I) (k:=k) (l:=l))
      (fun q=>if q (Fin.natAdd k s)=i then rawTopNativeTensorRootWeight432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) r q else 0)
      (fun q:(Fin k→I)×(Fin l→I)=>W r q.1*(if q.2 s=i then V r q.2 else 0))
      (fun q=>by
        unfold W V rawTopNativeTensorRootWeight432 rawTopNativeTensorConcat432 rawTopNativeTensorSplitEquiv432
        rw [Fin.prod_univ_add,abs_mul]
        by_cases hq:q (Fin.natAdd k s)=i <;>simp [hq] <;>ring)
    rw [he,Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,←Finset.sum_mul]
  unfold rawTopNativePinnedTensorMass432 at ⊢ hH
  simp_rw [h]
  calc
    _≤∑r:R,A*(∑w:Fin l→I,if w s=i then V r w else 0):=by
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_right (hT r)
      apply Finset.sum_nonneg
      intro q _
      unfold V rawTopNativeTensorRootWeight432
      split <;> positivity
    _=A*(∑r:R,∑w:Fin l→I,if w s=i then V r w else 0):=by rw [Finset.mul_sum]
    _≤A*B:=mul_le_mul_of_nonneg_left hH hA

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorConcatPolynomial432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorConcatRootCap432

#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorConcatPinnedLeft432
#print axioms Step17Source.Occupied.Marked.rawTopNativeTensorConcatPinnedRight432
