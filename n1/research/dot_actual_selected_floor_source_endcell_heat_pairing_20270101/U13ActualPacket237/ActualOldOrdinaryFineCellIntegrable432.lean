import ActualOldOrdinaryFineDifferenceSeam432
import ActualPhysicalTorusCore432
/-! Same actual smooth cell symbol analytic on physical complex
box implies true real physical Fourier integrability on compact
momentum box. Together with p236 no independent difference or
integrability callbacks for actual p210. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryFineCellIntegrable432(L:ℕ)(w:ℝ)(hw:0<w)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)
    (hA:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (r:ActualOldOrdinaryFineCell432 L)(d:LiftVector):
    IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*
      actualOldOrdinaryEndAliasSymbol432 L F r (fun i=>(p i:ℂ))) physicalMomentumBox:=by
  let E:=fun (p:Momentum)=>(fun i=>(p i:ℂ):HistMomentum)
  have hE:Continuous E:=by unfold E;fun_prop
  have hm:∀p∈physicalMomentumBox,E p∈actualHistoryComplexBox432 w:=by
    intro p hp i
    exact ⟨by change |p i|<Real.pi+w;have h:=abs_le.mpr (hp i);linarith,by simp [E,hw]⟩
  have hF:ContinuousOn (fun p:Momentum=>actualOldOrdinaryEndAliasSymbol432 L F r (E p))
      physicalMomentumBox:=(hA r).continuousOn.comp hE.continuousOn hm
  have hp:Continuous (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))):=by
    unfold dotLift;fun_prop
  exact (hp.continuousOn.mul hF).integrableOn_compact (by rw [actualOrdinaryEllBoxEq432];exact isCompact_Icc)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryFineCellIntegrable432
