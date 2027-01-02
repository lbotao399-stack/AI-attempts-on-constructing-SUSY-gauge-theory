import Step05ActualNativeFirstSpinPrincipalMap432
import ActualOldOrdinaryHistoryGramAlias432

/-! Exact selected principal compression rows and columns of the SAME
actual first Gram. Nonprincipal band entries remain untouched; this
does not assume the whole Gram is diagonal. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
noncomputable section

theorem actualFirstSpinRowMulOne432 {I J K : Type} [Fintype J] [DecidableEq J]
    (A:Matrix I J ℂ)(B:Matrix J K ℂ)(i:I)(j:J)(k:K)(a:ℂ)
    (h:∀q,A i q=if q=j then a else 0) : (A*B) i k=a*B j k := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [h]
  · intro q _ hq; simp [h,hq]
  · simp

theorem actualFirstSpinColMulOne432 {I J K : Type} [Fintype J] [DecidableEq J]
    (A:Matrix I J ℂ)(B:Matrix J K ℂ)(i:I)(j:J)(k:K)(a:ℂ)
    (h:∀q,B q k=if q=j then a else 0) : (A*B) i k=A i j*a := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [h]
  · intro q _ hq; simp [h,hq]
  · simp

theorem actualFirstSpinCoarsePlusColumn432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep) (i:Fin 4)(hi:i.val<2)(q:Fin 4) :
    ((1:Matrix (Fin 4) (Fin 4) ℂ)-
      actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0) q i =
      if q=i then 1 else 0 := by
  rw [actualFirstSpinCoarsePlus432]
  by_cases h:q=i
  · subst q; simp [hi]
  · simp [h,Ne.symm h]

theorem actualFirstSpinGramPlusRow432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)(i:Fin 4)(hi:i.val<2)
    (z:ActualOldOrdinaryCompression432 s.L) :
    actualOldOrdinaryHistoryGramAlias432 s tail 0 (actualFirstSpinPlusCompression432 s i hi) z =
      if z=actualFirstSpinPlusCompression432 s i hi then actualFirstSpinAmp432 s ^ 2 else 0 := by
  classical
  let p:=actualFirstSpinPlusCompression432 s i hi
  let b:=actualFirstSpinSlot432 s i
  let a:=actualFirstSpinAmp432 s
  let AF:=actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
  let AG:=actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
  let P:=actualOldOrdinaryHistoryFineBandAlias432 s tail 0
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0
  have hFP(q): (AF*P) p q=0 := by
    rw [actualFirstSpinRowMulOne432 AF P p b q 1 (actualFirstAFPlusRow432 s i hi)]
    simp [P,b,actualFirstSpinSlot432,actualFirstSpinFinePrincipalRow432,not_le.mpr hi]
  have hGC(q): (AG*C) p q=if q=i then a else 0 := by
    rw [actualFirstSpinRowMulOne432 AG C p i q a (actualFirstAGPlusRow432 s hm i hi)]
    change a*((1:Matrix (Fin 4) (Fin 4) ℂ)-_) i q=_
    rw [actualFirstSpinCoarsePlus432]
    by_cases e:q=i <;> simp [e,hi]
  have hF:(AF*P*AFᵀ) p z=0:=by simp [Matrix.mul_apply,hFP]
  have hG:(AG*C*AGᵀ) p z=a*AG z i:=by
    rw [actualFirstSpinRowMulOne432 _ _ p i z a hGC,Matrix.transpose_apply]
  change (AF*P*AFᵀ+AG*C*AGᵀ) p z=if z=p then a^2 else 0
  have hAG : AG z i = if z=p then a else 0 := actualFirstAGPlusColumn432 s hm i hi z
  rw [Matrix.add_apply,hF,zero_add,hG,hAG]
  by_cases e:z=p <;> simp [e,p,a,pow_two]

theorem actualFirstSpinGramMinusRow432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)(i:Fin 4)(hi : (2 : ℕ) ≤ i.val)
    (z:ActualOldOrdinaryCompression432 s.L) :
    actualOldOrdinaryHistoryGramAlias432 s tail 0 (actualFirstSpinMinusCompression432 s i hi) z =
      if z=actualFirstSpinMinusCompression432 s i hi then actualFirstSpinAmp432 s ^ 2 else 0 := by
  classical
  let p:=actualFirstSpinMinusCompression432 s i hi
  let b:=actualFirstSpinSlot432 s i
  let a:=actualFirstSpinAmp432 s
  let AF:=actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
  let AG:=actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
  let P:=actualOldOrdinaryHistoryFineBandAlias432 s tail 0
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0
  have hFP(q): (AF*P) p q=if q=b then a else 0 := by
    rw [actualFirstSpinRowMulOne432 AF P p b q a (actualFirstAFMinusRow432 s hm i hi)]
    have hP : P b q = if q=b ∧ (2 ≤ i.val) then 1 else 0 := actualFirstSpinFinePrincipalRow432 s tail i q
    rw [hP]
    by_cases e:q=b <;> simp [e,b,actualFirstSpinSlot432,hi]
  have hGC(q): (AG*C) p q=0 := by
    rw [actualFirstSpinRowMulOne432 AG C p i q 1 (actualFirstAGMinusRow432 s i hi)]
    change 1*((1:Matrix (Fin 4) (Fin 4) ℂ)-_) i q=_
    rw [actualFirstSpinCoarsePlus432]
    simp [Nat.not_lt.mpr hi]
  have hF:(AF*P*AFᵀ) p z=a*AF z b:=by
    rw [actualFirstSpinRowMulOne432 _ _ p b z a hFP,Matrix.transpose_apply]
  have hG:(AG*C*AGᵀ) p z=0:=by simp [Matrix.mul_apply,hGC]
  change (AF*P*AFᵀ+AG*C*AGᵀ) p z=if z=p then a^2 else 0
  have hAF : AF z b = if z=p then a else 0 := actualFirstAFMinusColumn432 s hm i hi z
  rw [Matrix.add_apply,hF,hG,add_zero,hAF]
  by_cases e:z=p <;> simp [e,p,a,pow_two]

theorem actualFirstSpinGramPlusColumn432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)(i:Fin 4)(hi:i.val<2)
    (z:ActualOldOrdinaryCompression432 s.L) :
    actualOldOrdinaryHistoryGramAlias432 s tail 0 z (actualFirstSpinPlusCompression432 s i hi) =
      if z=actualFirstSpinPlusCompression432 s i hi then actualFirstSpinAmp432 s ^ 2 else 0 := by
  classical
  let p:=actualFirstSpinPlusCompression432 s i hi
  let b:=actualFirstSpinSlot432 s i
  let a:=actualFirstSpinAmp432 s
  let AF:=actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
  let AG:=actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
  let P:=actualOldOrdinaryHistoryFineBandAlias432 s tail 0
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0
  have hF0(q): AFᵀ q p=if q=b then 1 else 0:=actualFirstAFPlusRow432 s i hi q
  have hG0(q): AGᵀ q p=if q=i then a else 0:=actualFirstAGPlusRow432 s hm i hi q
  have hP(q):P q b=0:=by
    change P q (histPrincipalAlias s.L s.hL,i)=_
    simp [P,actualFirstSpinFinePrincipalCol432,not_le.mpr hi]
  have hF:(AF*P*AFᵀ) z p=0:=by
    rw [actualFirstSpinColMulOne432 _ _ z b p 1 hF0]
    simp [Matrix.mul_apply,hP]
  have hGC: (AG*C) z i=AG z i:=by
    rw [actualFirstSpinColMulOne432 AG C z i i 1 (actualFirstSpinCoarsePlusColumn432 s tail i hi),mul_one]
  have hG:(AG*C*AGᵀ) z p=AG z i*a:=by
    rw [actualFirstSpinColMulOne432 _ _ z i p a hG0,hGC]
  change (AF*P*AFᵀ+AG*C*AGᵀ) z p=if z=p then a^2 else 0
  have hAG : AG z i = if z=p then a else 0 := actualFirstAGPlusColumn432 s hm i hi z
  rw [Matrix.add_apply,hF,zero_add,hG,hAG]
  by_cases e:z=p <;> simp [e,p,a,pow_two]

theorem actualFirstSpinGramMinusColumn432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)(i:Fin 4)(hi : (2 : ℕ) ≤ i.val)
    (z:ActualOldOrdinaryCompression432 s.L) :
    actualOldOrdinaryHistoryGramAlias432 s tail 0 z (actualFirstSpinMinusCompression432 s i hi) =
      if z=actualFirstSpinMinusCompression432 s i hi then actualFirstSpinAmp432 s ^ 2 else 0 := by
  classical
  let p:=actualFirstSpinMinusCompression432 s i hi
  let b:=actualFirstSpinSlot432 s i
  let a:=actualFirstSpinAmp432 s
  let AF:=actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
  let AG:=actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
  let P:=actualOldOrdinaryHistoryFineBandAlias432 s tail 0
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0
  have hF0(q): AFᵀ q p=if q=b then a else 0:=actualFirstAFMinusRow432 s hm i hi q
  have hG0(q): AGᵀ q p=if q=i then 1 else 0:=actualFirstAGMinusRow432 s i hi q
  have hP(q):P q b=if q=b then 1 else 0:=by
    have hP : P q b = if q=b ∧ (2 ≤ i.val) then 1 else 0 := actualFirstSpinFinePrincipalCol432 s tail i q
    rw [hP]
    simp [hi,b,actualFirstSpinSlot432]
  have hC(q):C q i=0:=by
    change ((1:Matrix (Fin 4) (Fin 4) ℂ)-_) q i=_
    rw [actualFirstSpinCoarsePlus432]
    by_cases e:q=i
    · subst q; simp [Nat.not_lt.mpr hi]
    · simp [Ne.symm e]
  have hF:(AF*P*AFᵀ) z p=AF z b*a:=by
    rw [actualFirstSpinColMulOne432 _ _ z b p a hF0,actualFirstSpinColMulOne432 AF P z b b 1 hP,mul_one]
  have hG:(AG*C*AGᵀ) z p=0:=by
    rw [actualFirstSpinColMulOne432 _ _ z i p 1 hG0]
    simp [Matrix.mul_apply,hC]
  change (AF*P*AFᵀ+AG*C*AGᵀ) z p=if z=p then a^2 else 0
  have hAF : AF z b = if z=p then a else 0 := actualFirstAFMinusColumn432 s hm i hi z
  rw [Matrix.add_apply,hF,hG,add_zero,hAF]
  by_cases e:z=p <;> simp [e,p,a,pow_two]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSpinGramPlusRow432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinGramMinusRow432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinGramPlusColumn432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinGramMinusColumn432
