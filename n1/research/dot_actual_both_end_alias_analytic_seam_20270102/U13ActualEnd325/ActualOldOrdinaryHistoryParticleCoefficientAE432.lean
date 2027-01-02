import ActualOldOrdinaryHistoryParticlePhysicalRead432
import ActualOldOrdinaryPhysicalCoefficientPuncture432
import ActualOldOrdinaryEndAliasSymbolCore432
import ActualOldOrdinaryAliasReflection432
/-! Actual original particle continuous physical coefficient, with exact
opposite fine Fourier phase. The positive-phase representative uses
both reflected momentum and opposite centered alias. Its cover Fourier
coefficient consequently reads the negative displacement, not a
complex conjugation of the analytic continuation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex Set MeasureTheory
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000

def actualOldOrdinaryParticleReflectedAlias432(L:ℕ)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(p:HistMomentum)(l:HistAlias L)(k:Fin 4):ℂ:=
  F (-p) (actualOldOrdinaryAliasReflect432 L l) k

theorem actualOldOrdinaryHistoryParticleCoefficientAE432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hodd:∀a∈s::tail,a.L%2=1)
    (j:Fin 4)(F:HistMomentum→HistAlias s.L→Fin 4→ℂ)
    (hF:∀x:Momentum,(∀i,|x i|≤Real.pi)→x≠0→
      let L:=s.L
      let p:=actualHistoryRealEmbed432 x
      let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
      let X:=fun l:HistAlias L=>actualOldOrdinaryPaperGraphX432 (fun k=>
        actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum L p l))
      let t:=actualOldOrdinaryVariableAliasT432 L (s.J-1) p
      ∀(l:HistAlias L)(i:Fin 2),
        F p l (actualOldOrdinaryPlusSpin432 i)=
          -t l*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i) ∧
        F p l (actualOldOrdinaryMinusSpin432 i)=t l*C j (actualOldOrdinaryMinusSpin432 i))
    (r:ActualOldOrdinaryFineCell432 s.L)(d:LiftVector):
    actualPhysicalScalarComplexCoeff432
      (fun x:Momentum=>actualOldOrdinaryHistoryCellEpLiteral432 s tail (actualHistoryRealEmbed432 x) j r) d=
      actualPhysicalScalarComplexCoeff432 (fun x:Momentum=>
        actualOldOrdinaryEndAliasSymbol432 s.L (actualOldOrdinaryParticleReflectedAlias432 s.L F) r
          (actualHistoryRealEmbed432 (-x))) d:=by
  apply actualOldOrdinaryPhysicalCoefficientPuncture432
  intro x hx h0
  have hx':∀i,|x i|≤Real.pi:=fun i=>abs_le.mpr (hx i)
  let p:=actualHistoryRealEmbed432 x
  let C:Matrix (Fin 4) (Fin 4) ℂ:=1-actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p
  let X:=fun l:HistAlias s.L=>actualOldOrdinaryPaperGraphX432 (fun k=>
      actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 k) (histAliasMomentum s.L p l))
  let t:=actualOldOrdinaryVariableAliasT432 s.L (s.J-1) p
  have he:actualHistoryRealEmbed432 (-x)=-p:=by
    funext i;simp [p,actualHistoryRealEmbed432]
  rw [he]
  unfold actualOldOrdinaryEndAliasSymbol432
  have hreflect:=actualOldOrdinaryAliasInverseOppositePhase432 s.L s.hL
    (hodd s (List.mem_cons_self ..)) p (fun l=>F p l r.2) r.1
  have hbank:(fun l=>actualOldOrdinaryParticleReflectedAlias432 s.L F (-p) l r.2)=
    (fun l=>F p (actualOldOrdinaryAliasReflect432 s.L l) r.2):=by
    funext l;simp [actualOldOrdinaryParticleReflectedAlias432]
  rw [hbank,←hreflect]
  have hphase(l:HistAlias s.L):
      (actualAliasPhysicalPhase432 s.L p l r.1)⁻¹=
      Complex.exp (-Complex.I*(∑i:Fin 4,histAliasMomentum s.L p l i*
        (actualHistAliasOffset432 s.L r.1 i:ℂ))):=by
    rw [←actualOldOrdinaryAliasPhaseExisting432]
    unfold actualOldOrdinaryFineAliasPhase432
    rw [←Complex.exp_neg]
    congr 1
    ring
  have hread(i:Fin 2):=actualOldOrdinaryHistoryParticlePhysicalRead432 s tail hodd x hx' h0 r.1 j i
  have hh:∀(l:HistAlias s.L)(i:Fin 2),
      F p l (actualOldOrdinaryPlusSpin432 i)=
        -t l*(∑k:Fin 2,C j (actualOldOrdinaryMinusSpin432 k)*X l k i) ∧
      F p l (actualOldOrdinaryMinusSpin432 i)=t l*C j (actualOldOrdinaryMinusSpin432 i):=
    hF x hx' h0
  rcases r with ⟨rr,sp⟩
  by_cases hi:sp.val<2
  · let i:Fin 2:=⟨sp.val,hi⟩
    have hs:sp=actualOldOrdinaryPlusSpin432 i:=by apply Fin.ext;rfl
    rw [hs,(hread i).1]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [(hh l i).1,hphase]
    ring
  · let i:Fin 2:=⟨sp.val-2,by have hh:=sp.isLt;omega⟩
    have hs:sp=actualOldOrdinaryMinusSpin432 i:=by
      apply Fin.ext;change sp.val=i.val+2;dsimp [i];omega
    rw [hs,(hread i).2]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [(hh l i).2,hphase]
    ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistoryParticleCoefficientAE432
