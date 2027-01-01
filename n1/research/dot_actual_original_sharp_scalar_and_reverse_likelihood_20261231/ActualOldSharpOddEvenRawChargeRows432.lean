import ActualOldSharpNativeComplexFunctionalChargeAnti432

/-! Exact literal native dual charge anti-linear row on raw
physical plane strength and point fermion, with the actual
onsite spinJ matrix (no opposite fitted phase). Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualU2SpinReality
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldChargeAntiSourceOnsite432 {k:ℕ}(f:Fin k→Slot n→ℂ)(j:Fin k)
    (x:Site n)(l:Fin 4)(a:Fin 3):
    actualOldChargeAntiSourceRow432 f j (x,l,a)=
      -∑b:Fin 4,star (f j (x,b,a))*spinJ b l:=by
  classical
  unfold actualOldChargeAntiSourceRow432 ActualOldOrderedWordMixed432.sourceRightMul432
  simp only [Matrix.neg_apply,orderedMatrix,Equiv.symm_apply_apply,mul_neg,Finset.sum_neg_distrib]
  rw [Equiv.sum_comp (slotOrder n).symm]
  simp only [J,liftSpin,Fintype.sum_prod_type]
  simp [mul_ite,Finset.sum_ite_eq']

theorem actualOldOddPlaneChargeAnti432(U:Config n)(x:Site n)(i j α:Fin 4)(k:Slot n):
    actualOldChargeAntiSourceRow432 (fun _ :Fin 1=>actualOldOddPlaneRead432 U x i j α) 0 k=
      if k.1=x then -(curvatureCoord U x i j k.2.2:ℂ)*spinJ α k.2.1 else 0:=by
  rcases k with ⟨y,l,a⟩
  rw [actualOldChargeAntiSourceOnsite432]
  by_cases h:y=x
  · subst y
    simp [actualOldOddPlaneRead432,Complex.conj_ofReal,mul_ite,Finset.sum_ite_eq',neg_mul,eq_comm]
  · simp [actualOldOddPlaneRead432,h]

theorem actualOldPointChargeAnti432(x:Site n)(α:Fin 4)(a:Fin 3)(k:Slot n):
    actualOldChargeAntiSourceRow432 (fun _ :Fin 1=>fun i=>if i=(x,α,a) then 1 else 0) 0 k=
      if k.1=x∧k.2.2=a then -spinJ α k.2.1 else 0:=by
  rcases k with ⟨y,l,b⟩
  rw [actualOldChargeAntiSourceOnsite432]
  by_cases hy:y=x <;> by_cases hb:b=a <;>
    simp [hy,hb,mul_ite,Finset.sum_ite_eq',eq_comm]

theorem actualOldSpinJChiralityBlocks432(i j:Fin 4)
    (h:(i.val<2)≠(j.val<2)):
    spinJ i j=0:=by
  fin_cases i <;> fin_cases j <;> simp_all [spinJ]

end
end XuGap
