import ActualOldOrdinaryHistoryEndsAlias432
import ActualOldOrdinaryHistoryGramRealUnit432
import ActualOldOrdinaryVariableProjectionGraphRange432
import ActualOldOrdinaryAliasParticleNormal432
import ActualOldOrdinaryAliasParticleAdjointSolve432
import ActualOldOrdinaryAliasParticleAdjointIdentity432
/-! Exact reconstructed original Ep† Eq5 at real punctured
momenta, derived from same actual K/T inverse and the original
alias graph normal equations. This is real adjoint only; analytic
continuation uses reflected transpose at opposite p separately. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators ComplexConjugate
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryHistoryParticleAliasGraph432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (hM:actualOldOrdinarySpinWidthLiteral432 tail%2=1)
    (p:HistMomentum)(hp:∀i,conj (p i)=p i)
    (hD:actualOldOrdinarySpinPrincipalDLiteral432 (s::tail) p≠0)
    (hH:actualOldOrdinaryVariableSpinHden432 (s::tail) p≠0)
    (hDl:∀l:HistAlias s.L,actualOldOrdinarySpinPrincipalDLiteral432 tail (histAliasMomentum s.L p l)≠0)
    (hHl:∀l:HistAlias s.L,actualOldOrdinaryVariableSpinHden432 tail (histAliasMomentum s.L p l)≠0)
    (z:Fin 4→ℂ)(l:HistAlias s.L):
    let L:=s.L
    let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
    let Y:=actualOldOrdinaryPaperGraphY432 (fun i=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum L p l))
    (fun i=>((actualOldOrdinaryHistoryEpAlias432 s tail p)ᴴ*ᵥ z) (l,i))=
      actualOldOrdinaryCoarseEmptyJoin432 Y (fun i=>
        actualOldOrdinaryVariableAliasT432 L (s.J-1) p l*actualOldOrdinarySpinMinusRead432 ((1-H)*ᵥ z) i):=by
  let L:=s.L
  let m:=s.J-1
  let H:=actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let P:=fun a:HistAlias L=>actualOldOrdinaryVariableSpinProjectionLiteral432 tail (histAliasMomentum L p a)
  let Pa:=actualOldOrdinaryCellAliasBandDiagonal432 L P
  let X:=fun a:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun i=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum L p a))
  let Y:=fun a:HistAlias L=>actualOldOrdinaryPaperGraphY432 (fun i=>
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i) (histAliasMomentum L p a))
  let Xc:=actualOldOrdinaryPaperGraphX432 (fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail)
    (actualOldOrdinaryBandKernelLiteral432 i) p)
  let Yc:=actualOldOrdinaryPaperGraphY432 (fun i=>actualOldOrdinarySpinGraphAlias432 (s::tail)
    (actualOldOrdinaryBandKernelLiteral432 i) p)
  let F:=actualOldOrdinaryVariableAFAlias432 L m p
  let G:=actualOldOrdinaryVariableAGAlias432 L m p
  let W:=actualOldOrdinaryHistoryGramAlias432 s tail p
  let zC:=(1-H)*ᵥ z
  let y:=W⁻¹*ᵥ(G*ᵥ zC)
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hTail:∀a∈tail,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
  have hPc(a:HistAlias L):=actualOldOrdinaryVariableProjectionRealLaws432 tail hTail
    (histAliasMomentum L p a) (actualOldOrdinaryAliasMomentumReal432 L p a hp) (hDl a) (hHl a)
  have hHc:=actualOldOrdinaryVariableProjectionRealLaws432 (s::tail) hodd p hp hD hH
  have hPa:=actualOldOrdinaryAliasBandProjectionLaws432 L P (fun a=>(hPc a).1) (fun a=>(hPc a).2.1)
  have hC:(1-H)*(1-H)=1-H:=by
    have hh:H*H=H:=hHc.1
    rw [sub_mul,one_mul,mul_sub,mul_one,hh,sub_self,sub_zero]
  have hCh:(1-H)ᴴ=1-H:=by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hHc.2.1]
  have hGraph:=actualOldOrdinaryVariableGraphTransfer432 s tail hLodd hM p
  have hY:Xcᴴ=Yc:=hHc.2.2.1
  have hCUnit:IsUnit (1+Xc*Yc).det:=by rw [←hY];exact (actualOldOrdinaryRealGraphCoarseUnit432 Xc).2
  have hdet:=actualOldOrdinaryHistoryGramRealUnit432 s tail hodd hM p hp hD hH hDl hHl
  have hR(a:HistAlias L)(v:Fin 4→ℂ):actualOldOrdinarySpinMinusRead432 (P a*ᵥv)=
      X a*ᵥactualOldOrdinarySpinPlusRead432 (P a*ᵥv):=
    (actualOldOrdinaryVariableProjectionGraphRange432 tail (histAliasMomentum L p a) (hDl a) (hHl a) v).1
  have hK(v:Fin 4→ℂ):H*ᵥv=0↔actualOldOrdinarySpinPlusRead432 v=-(Yc*ᵥactualOldOrdinarySpinMinusRead432 v):=
    (actualOldOrdinaryVariableProjectionGraphRange432 (s::tail) p hD hH v).2
  have hKl(a:HistAlias L)(v:Fin 4→ℂ):P a*ᵥv=0↔actualOldOrdinarySpinPlusRead432 v=-(Y a*ᵥactualOldOrdinarySpinMinusRead432 v):=
    (actualOldOrdinaryVariableProjectionGraphRange432 tail (histAliasMomentum L p a) (hDl a) (hHl a) v).2
  have hzC:(1-H)*ᵥ zC=zC:=by dsimp [zC];rw [Matrix.mulVec_mulVec,hC]
  have hnorm:=actualOldOrdinaryAliasParticleNormal432 L m p P H X Xc Yc hR hK hGraph.1 hCUnit hPa.1 hC hdet zC hzC
  change Pa*ᵥ(Fᵀ*ᵥy)=0 ∧ (1-H)*ᵥ(Gᵀ*ᵥy)=zC at hnorm
  have hread:=actualOldOrdinaryAliasParticleAdjointSolve432 L m p P H Y Yc hKl hK hGraph.2 y zC hnorm.1 hnorm.2 l
  have hTr:=actualOldOrdinaryAliasAugmentedReal432 L m hLodd p hp
  have he: (actualOldOrdinaryHistoryEpAlias432 s tail p)ᴴ=Fᵀ*W⁻¹*G*(1-H):=
    actualOldOrdinaryAliasParticleAdjointIdentity432 Pa (1-H) F G hPa.2 hCh hTr.1 hTr.2
  have hev:(actualOldOrdinaryHistoryEpAlias432 s tail p)ᴴ*ᵥz=Fᵀ*ᵥy:=by
    rw [he]
    simp only [y,zC,Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [hev]
  exact hread
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryParticleAliasGraph432
