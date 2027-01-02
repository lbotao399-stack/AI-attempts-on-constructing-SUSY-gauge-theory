import ActualOldOrdinaryVariableProjectedEndPrincipal432
import ActualOldOrdinaryPaperProjectionGraphFixed432
/-! Actual original particle row counterpart to complementary Eq6.
Same literal C=1-H, actual occupied H fixes (a,X_c a), hence
C_− row times X_c equals negative C_+ row. Exact t_l² X_l
recurrence isolates actual principal row without a conjugation
or a pole inverse anywhere near the complex origin. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex Step17Source.Occupied.Marked
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableComplementGraphRow432(steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hD:actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 steps p≠0)(j:Fin 4)(i:Fin 2):
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
    let C:=1-H
    let X:=actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 k) p)
    (∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X k i)=
      -C j (actualOldOrdinaryPlusSpin432 i):=by
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 steps p
  let C:=1-H
  let v:=fun k=>actualOldOrdinarySpinGraphAlias432 steps (actualOldOrdinaryBandKernelLiteral432 k) p
  let X:=actualOldOrdinaryPaperGraphX432 v
  let f:=actualOldOrdinarySpinPrincipalDLiteral432 steps p/actualOldOrdinaryVariableSpinHden432 steps p
  let a:Fin 2→ℂ:=Pi.single i (1:ℂ)
  let z:=actualOldOrdinarySpinJoin432 a (X*ᵥa)
  have hp:=actualOldOrdinaryVariableBandGraphParameters432 steps p hD hH
  have hf:H*ᵥ z=z:=by dsimp only [H];rw [hp.1];exact actualOldOrdinaryPaperGraphFixed432 f v hp.2 a
  have hz:C*ᵥ z=0:=by dsimp only [C];rw [Matrix.sub_mulVec,Matrix.one_mulVec,hf,sub_self]
  have hplus:∀k:Fin 2,z (actualOldOrdinaryPlusSpin432 k)=a k:=by
    intro k;exact congrFun (actualOldOrdinarySpinJoinPlus432 a (X*ᵥa)) k
  have hminus:∀k:Fin 2,z (actualOldOrdinaryMinusSpin432 k)=X k i:=by
    intro k
    rw [show z (actualOldOrdinaryMinusSpin432 k)=(X*ᵥa) k from
      congrFun (actualOldOrdinarySpinJoinMinus432 a (X*ᵥa)) k]
    simp [Matrix.mulVec,dotProduct,a,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  have he:=congrFun hz j
  change (∑k:Fin 4,C j k*z k)=0 at he
  simp only [Fin.sum_univ_four] at he
  have hplus0:z 0=a 0:=hplus 0
  have hplus1:z 1=a 1:=hplus 1
  have hminus0:z 2=X 0 i:=hminus 0
  have hminus1:z 3=X 1 i:=hminus 1
  rw [hplus0,hplus1,hminus0,hminus1] at he
  change (∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X k i)=
    -C j (actualOldOrdinaryPlusSpin432 i)
  fin_cases i <;> simp [a,Pi.single_apply,actualOldOrdinaryMinusSpin432,actualOldOrdinaryPlusSpin432,Fin.sum_univ_two] at he ⊢ <;> linear_combination he

theorem actualOldOrdinaryVariableProjectedParticleRowPrincipal432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hL:s.L%2=1)(hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)(j:Fin 4)(i:Fin 2)
    (a:HistAlias s.L)(ha:actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p a≠0):
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let C:=1-H
    let X:=fun l=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
    let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
    (∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X a k i)=
      (t a^2)⁻¹*(-C j (actualOldOrdinaryPlusSpin432 i)-
        ∑l∈Finset.univ.erase a,t l^2*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i)):=by
  let C:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let X:=fun l=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
  let Xc:=actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 (s::tail) (actualOldOrdinaryBandKernelLiteral432 k) p)
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  let z:=fun k=>C j (actualOldOrdinaryMinusSpin432 k)
  have hX:Xc=∑l,t l^2 • X l:=(actualOldOrdinaryVariableGraphTransfer432 s tail hL hM p).1
  have ht:Xcᵀ=∑l,t l^2 • (X l)ᵀ:=by rw [hX,Matrix.transpose_sum];simp
  have hh:=actualOldOrdinaryProjectedGraphSum432 t (fun l=>(X l)ᵀ) Xcᵀ ht z i
  have hc:=actualOldOrdinaryVariableComplementGraphRow432 (s::tail) p hD hH j i
  have he: (Xcᵀ*ᵥz) i=-C j (actualOldOrdinaryPlusSpin432 i):=by
    unfold Matrix.mulVec dotProduct
    change (∑k:Fin 2,Xc k i*z k)=_
    exact (Finset.sum_congr rfl (fun k _=>mul_comm _ _)).trans hc
  rw [he,←Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hh
  have hrow(l:HistAlias s.L):((X l)ᵀ*ᵥz) i=
      ∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i:=by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl;intro k _;exact mul_comm _ _
  simp_rw [hrow] at hh
  have hh':t a^2*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X a k i)=
    -C j (actualOldOrdinaryPlusSpin432 i)-
      ∑l∈Finset.univ.erase a,t l^2*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i):=by linear_combination hh
  change (∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X a k i)=_
  rw [←hh']
  field_simp [ha]
  rfl
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableComplementGraphRow432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableProjectedParticleRowPrincipal432
