import ActualOldOrdinaryHistoryHoleAliasGraph432
import ActualOldOrdinaryOrdinaryGramPunctured432
import ActualOldOrdinaryHistoryAllRealPunctures432
/-! Exact original reconstructed physical Eh cell coefficient at a
nonzero real centered momentum. Same p272 physical DFT and actual
p299 occupied graph formula, every physical plus/minus spin read
is finite true alias sum, no arbitrary puncture callback. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHistoryHolePhysicalRead432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (x:Fin 4→ℝ)(hx:∀i,|x i|≤Real.pi)(h0:x≠0)
    (r:HistAlias s.L)(j:Fin 4)(i:Fin 2):
    let L:=s.L
    let m:=s.J-1
    let p:=actualHistoryRealEmbed432 x
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum L p l))
    let E:=actualOldOrdinaryHistoryCellEhLiteral432 s tail p
    E (r,actualOldOrdinaryPlusSpin432 i) j=
      (∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r*
        actualOldOrdinaryVariableAliasT432 L m p l*H (actualOldOrdinaryPlusSpin432 i) j)/(L:ℂ)^2 ∧
    E (r,actualOldOrdinaryMinusSpin432 i) j=
      (∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r*
        actualOldOrdinaryVariableAliasT432 L m p l*
          (X l*ᵥ(fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i)/(L:ℂ)^2:=by
  let L:=s.L
  let m:=s.J-1
  let p:=actualHistoryRealEmbed432 x
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum L p l))
  let t:=actualOldOrdinaryVariableAliasT432 L m p
  let z:Fin 4→ℂ:=Pi.single j 1
  let E:=actualOldOrdinaryHistoryCellEhLiteral432 s tail p
  let Ea:=actualOldOrdinaryHistoryEhAlias432 s tail p
  let U:=actualOldOrdinarySpinCellDFT432 L p
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hTail:∀a∈tail,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
  have hM:=actualOldOrdinarySpinWidthOddFromSteps432 tail hTail
  have hp:∀i,conj (p i)=p i:=by intro i;simp [p,actualHistoryRealEmbed432]
  obtain ⟨hD,hH,hDl,hHl⟩:=actualOldOrdinaryHistoryAllRealPunctures432 s tail hodd x hx h0
  have hU:=actualOldOrdinaryHistoryGramPunctured432 s tail hodd x hx h0
  have hE:E=U*Ea:=(actualOldOrdinaryHistoryEndsAlias432 s tail hLodd p hU).2
  have hA:=actualOldOrdinaryHistoryHoleAliasGraph432 s tail hodd hM p hp hD hH hDl hHl z
  have hcol:H*ᵥz=fun k=>H k j:=by
    funext k;simp [Matrix.mulVec,dotProduct,z,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  change Ea*ᵥ z=actualOldOrdinaryFineGraphJoin432 L X (fun r=>t r.1*actualOldOrdinarySpinPlusRead432 (H*ᵥ z) r.2) at hA
  rw [hcol] at hA
  let a:=fun r:HistAlias L×Fin 2=>t r.1*H (actualOldOrdinaryPlusSpin432 r.2) j
  change Ea*ᵥz=actualOldOrdinaryFineGraphJoin432 L X a at hA
  have he:E*ᵥz=U*ᵥactualOldOrdinaryFineGraphJoin432 L X a:=by rw [hE,←Matrix.mulVec_mulVec,hA]
  have hcolE:E*ᵥz=fun k=>E k j:=by
    funext k;simp [Matrix.mulVec,dotProduct,z,Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  rw [hcolE] at he
  have hread(k:Fin 4):E (r,k) j=
    (∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r*
      actualOldOrdinaryFineGraphJoin432 L X a (l,k))/(L:ℂ)^2:=by
    rw [congrFun he (r,k)]
    unfold U Matrix.mulVec dotProduct actualOldOrdinarySpinCellDFT432 actualOldOrdinaryCellDFT432
    rw [Fintype.sum_prod_type]
    have hh(l:HistAlias L):(∑b:Fin 4,(if k=b then actualAliasPhysicalPhase432 L p l r/(L:ℂ)^2 else 0)*
      actualOldOrdinaryFineGraphJoin432 L X a (l,b))=
      actualAliasPhysicalPhase432 L p l r*actualOldOrdinaryFineGraphJoin432 L X a (l,k)/(L:ℂ)^2:=by
      rw [Finset.sum_eq_single k]
      · simp;ring
      · intro b _ hb;simp [Ne.symm hb]
      · simp
    simp_rw [hh]
    rw [Finset.sum_div]
  change E (r,actualOldOrdinaryPlusSpin432 i) j=
    (∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r*t l*H (actualOldOrdinaryPlusSpin432 i) j)/(L:ℂ)^2 ∧
    E (r,actualOldOrdinaryMinusSpin432 i) j=
    (∑l:HistAlias L,actualAliasPhysicalPhase432 L p l r*t l*(X l*ᵥ(fun k=>H (actualOldOrdinaryPlusSpin432 k) j)) i)/(L:ℂ)^2
  constructor
  · rw [hread]
    simp_rw [actualOldOrdinaryFineGraphJoinPlus432]
    congr 1
    apply Finset.sum_congr rfl;intro l _;dsimp [a,t];ring
  · rw [hread]
    simp_rw [actualOldOrdinaryFineGraphJoinMinus432]
    congr 1
    apply Finset.sum_congr rfl;intro l _
    have hh:(fun k=>a (l,k))=t l • (fun k=>H (actualOldOrdinaryPlusSpin432 k) j):=rfl
    rw [hh,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryHolePhysicalRead432
