import ActualOldOrdinaryEndPhysicalDiffCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval
set_option maxHeartbeats 1200000
theorem actualOldOrdinaryEndDiffCoefficientPointwise432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C:ℝ)(hη:0<η)(hw:η<w)(hwpi:w≤Real.pi/2)
    (hC:0≤C)(hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l)
    (r:ActualOldOrdinaryFineCell432 L)(μ:Fin 4)
    (hAd:DifferentiableOn ℂ (actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ)
      (actualHistoryComplexBox432 w))
    (hSd:ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ) w)
    (d:LiftVector):
    ‖actualOldOrdinaryEndAliasDiffCoefficient432 L hL F r μ d‖≤
      (Real.exp (4*w)*C*((2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi))*
        (∑' z:ℤ,actualHistIntegerWeight432 z)^4)*
      Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/((L:ℝ)^2*Real.sqrt L):=by
  let C1:=Real.exp (4*w)*C*((2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi))*
    (∑' z:ℤ,actualHistIntegerWeight432 z)^4
  have hw0:0≤w:=by linarith
  have hC1:0≤C1:=by dsimp [C1];positivity
  have hB:∀p∈actualHistoryComplexBox432 w,‖actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ p‖≤
      C1/((L:ℝ)^2*Real.sqrt L):=by
    intro p hp
    have hx:∀i,|(p i).re|≤3*Real.pi/2:=by
      intro i;have h:|(p i).re|<Real.pi+w:=(hp i).1;linarith
    exact actualOldOrdinaryAliasInverseDiffPrice432 L j hL hodd (by omega) p (fun l=>F p l r.2) r.1 μ w C
      hw0 hC (fun i=>(hp i).2.le) hx (fun l=>hF p hp l r.2)
  have h:=actualOldOrdinaryComplexCoverDecay432 (actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ)
      η w (C1/((L:ℝ)^2*Real.sqrt L)) hη hw (by positivity) hAd hSd hB d
  unfold actualOldOrdinaryEndAliasDiffCoefficient432
  calc
    _≤(C1/((L:ℝ)^2*Real.sqrt L))*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=h
    _=_:=by dsimp [C1];ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndDiffCoefficientPointwise432
