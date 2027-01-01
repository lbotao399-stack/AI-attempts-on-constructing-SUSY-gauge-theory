import ActualOldOrdinaryEndPhysicalPointwiseBase432
import ActualOldOrdinaryEndDiffCoefficientPointwise432
import ActualOldOrdinaryEndPhysicalDiffEq432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval
set_option maxHeartbeats 1000000
theorem actualOldOrdinarySmoothEndL2Base432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C:ℝ)(hη:0<η)(hw:η<w)
    (hC:0≤C)(hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hA:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hS:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w)
    (d:LiftVector):
    let C0:=Real.exp (4*w)*C*(∑' z:ℤ,actualHistIntegerWeight432 z)^4
    let Q:=Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryEndAliasPhysical432 L F r d‖^2)≤
      2*C0*Q*Real.sqrt L:=by
  dsimp only
  let C0:=Real.exp (4*w)*C*(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let Q:=Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))
  have hC0:0≤C0:=by dsimp [C0];positivity
  have hQ:0≤Q:=(Real.exp_pos _).le
  simpa [mul_assoc,C0,Q] using actualOldOrdinaryFineCellL2Price432 L hL 0 (C0*Q) (by positivity)
    (fun r=>actualOldOrdinaryEndAliasPhysical432 L F r d)
    (by intro r;simpa [C0,Q] using actualOldOrdinaryEndPhysicalPointwise432 L j hL hodd hj F η w C hη hw hC hF r (hA r) (hS r) d)

theorem actualOldOrdinarySmoothEndL2Diff432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C:ℝ)(hη:0<η)(hw:η<w)(hwpi:w≤Real.pi/2)
    (hC:0≤C)(hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l)
    (μ:Fin 4)(d:LiftVector)
    (hAd:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ)
      (actualHistoryComplexBox432 w))
    (hSd:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasDifferenceSymbol432 L hL F r μ) w)
    (hI:∀r:ActualOldOrdinaryFineCell432 L,∀d:LiftVector,actualOldOrdinaryEndIntegrable432 L F r d):
    let C1:=Real.exp (4*w)*C*((2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi))*
      (∑' z:ℤ,actualHistIntegerWeight432 z)^4
    let Q:=Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryEndAliasPhysicalDiff432 L hL F r μ d‖^2)≤
      2*C1*Q*Real.sqrt L/(L:ℝ):=by
  dsimp only
  let C1:=Real.exp (4*w)*C*((2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi))*
    (∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let Q:=Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))
  have hw0:0≤w:=by linarith
  have hC1:0≤C1:=by dsimp [C1];positivity
  have hQ:0≤Q:=(Real.exp_pos _).le
  simpa [mul_assoc,C1,Q] using actualOldOrdinaryFineCellL2Price432 L hL 1 (C1*Q) (by positivity)
      (fun r=>actualOldOrdinaryEndAliasPhysicalDiff432 L hL F r μ d)
      (by
        intro r
        rw [actualOldOrdinaryEndPhysicalDiffEq432 L hL F r μ d (hI _ _) (hI r d)]
        simpa [C1,Q,pow_succ] using actualOldOrdinaryEndDiffCoefficientPointwise432 L j hL hodd hj F η w C hη hw hwpi hC hF r μ (hAd r) (hSd r) d)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySmoothEndL2Base432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySmoothEndL2Diff432
