import ActualOldOrdinaryHistoryParticleAliasGraph432
import ActualOldOrdinaryHistoryAllRealPunctures432
import ActualOldOrdinaryOrdinaryGramPunctured432
/-! Actual original particle alias ROW at real punctured p.
From same actual Ep† graph, real t, X†=Y and C†=C give
fine-plus -t_l C_rowminus X_l; fine-minus t_l C_rowminus.
This converts to a holomorphic row formula later, not complex
conjugation of a strip function. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHistoryParticleAliasRowRead432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀b∈s::tail,b.L%2=1)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0)
    (l:HistAlias s.L)(j:Fin 4)(i:Fin 2):
    let p:=actualHistoryRealEmbed432 x
    let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let X:=actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    let E:=actualOldOrdinaryHistoryEpAlias432 s tail p
    E j (l,actualOldOrdinaryPlusSpin432 i)=
      -t l*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X k i) ∧
    E j (l,actualOldOrdinaryMinusSpin432 i)=t l*C j (actualOldOrdinaryMinusSpin432 i):=by
  let p:=actualHistoryRealEmbed432 x
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let C:=1-H
  let v:=fun k=>actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l)
  let X:=actualOldOrdinaryPaperGraphX432 v
  let Y:=actualOldOrdinaryPaperGraphY432 v
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  let E:=actualOldOrdinaryHistoryEpAlias432 s tail p
  let z:Fin 4→ℂ:=Pi.single j 1
  have hL:=hodd s (List.mem_cons_self ..)
  have hTail:∀b∈tail,b.L%2=1:=fun b hb=>hodd b (List.mem_cons_of_mem s hb)
  have hM:=actualOldOrdinarySpinWidthOddFromSteps432 tail hTail
  have hp:∀i,conj (p i)=p i:=by intro i;simp [p,actualHistoryRealEmbed432]
  obtain ⟨hD,hH,hDl,hHl⟩:=actualOldOrdinaryHistoryAllRealPunctures432 s tail hodd x hx h0
  have hHc:=actualOldOrdinaryVariableProjectionRealLaws432 (s::tail) hodd p hp hD hH
  have hPc:=actualOldOrdinaryVariableProjectionRealLaws432 tail hTail (histAliasMomentum s.L p l)
    (actualOldOrdinaryAliasMomentumReal432 s.L p l hp) (hDl l) (hHl l)
  have hC:Cᴴ=C:=by dsimp only [C];rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hHc.2.1]
  have hY:Xᴴ=Y:=hPc.2.2.1
  have ht:conj (t l)=t l:=actualOldOrdinaryAliasTransferReal432 s.L (s.J-1) hL p hp l
  have hCe(k:Fin 4):conj (C k j)=C j k:=congrFun (congrFun hC j) k
  have hYe(k:Fin 2):conj (Y i k)=X k i:=by rw [←hY];simp
  have hEcol:Eᴴ*ᵥz=fun r=>conj (E j r):=by
    funext r
    simp [Matrix.mulVec,dotProduct,z,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  have hCcol:C*ᵥz=fun k=>C k j:=by
    funext k
    simp [Matrix.mulVec,dotProduct,z,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  have he:=actualOldOrdinaryHistoryParticleAliasGraph432 s tail hodd hM p hp hD hH hDl hHl z l
  change (fun k=>(Eᴴ*ᵥ z) (l,k))=actualOldOrdinaryCoarseEmptyJoin432 Y (fun k=>t l*actualOldOrdinarySpinMinusRead432 (C*ᵥ z) k) at he
  rw [hEcol,hCcol] at he
  let b:=fun k:Fin 2=>t l*C (actualOldOrdinaryMinusSpin432 k) j
  change (fun i=>conj (E j (l,i)))=actualOldOrdinaryCoarseEmptyJoin432 Y b at he
  have hplus:=congrFun he (actualOldOrdinaryPlusSpin432 i)
  have hminus:=congrFun he (actualOldOrdinaryMinusSpin432 i)
  change conj (E j (l,actualOldOrdinaryPlusSpin432 i))=
    actualOldOrdinarySpinPlusRead432 (actualOldOrdinaryCoarseEmptyJoin432 Y b) i at hplus
  change conj (E j (l,actualOldOrdinaryMinusSpin432 i))=
    actualOldOrdinarySpinMinusRead432 (actualOldOrdinaryCoarseEmptyJoin432 Y b) i at hminus
  unfold actualOldOrdinaryCoarseEmptyJoin432 at hplus hminus
  rw [actualOldOrdinarySpinJoinPlus432] at hplus
  rw [actualOldOrdinarySpinJoinMinus432] at hminus
  change E j (l,actualOldOrdinaryPlusSpin432 i)=-t l*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X k i) ∧
    E j (l,actualOldOrdinaryMinusSpin432 i)=t l*C j (actualOldOrdinaryMinusSpin432 i)
  constructor
  · have h:=congrArg (fun c:ℂ=>conj c) hplus
    rw [Complex.conj_conj] at h
    change E j (l,actualOldOrdinaryPlusSpin432 i)=conj (-(Y*ᵥb) i) at h
    rw [h]
    unfold Matrix.mulVec dotProduct
    simp only [map_neg,map_sum,map_mul,b,ht,hCe,hYe]
    rw [←Finset.sum_neg_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring
  · have h:=congrArg (fun c:ℂ=>conj c) hminus
    rw [Complex.conj_conj] at h
    change E j (l,actualOldOrdinaryMinusSpin432 i)=conj (t l*C (actualOldOrdinaryMinusSpin432 i) j) at h
    rw [map_mul,ht,hCe] at h
    exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryParticleAliasRowRead432
