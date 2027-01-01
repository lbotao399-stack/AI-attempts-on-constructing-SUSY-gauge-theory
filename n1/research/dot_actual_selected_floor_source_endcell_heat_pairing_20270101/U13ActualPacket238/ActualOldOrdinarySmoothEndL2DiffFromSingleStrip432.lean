import ActualOldOrdinaryFineCellIntegrable432
/-! Actual inherited smooth fine-difference L² from the single
actual cell analytic strip. True integer carry preserves seam
and differentiability, same symbol real integrable. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval
set_option maxHeartbeats 1000000

theorem actualOldOrdinarySmoothEndL2DiffFromSingleStrip432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C:ℝ)(hη:0<η)(hw:η<w)(hwpi:w≤Real.pi/2)
    (hC:0≤C)(hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l)
    (μ:Fin 4)(d:LiftVector)
    (hA:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hS:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w):
    let C1:=Real.exp (4*w)*C*((2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi))*
      (∑' z:ℤ,actualHistIntegerWeight432 z)^4
    let Q:=Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryEndAliasPhysicalDiff432 L hL F r μ d‖^2)≤
      2*C1*Q*Real.sqrt L/(L:ℝ):=by
  exact actualOldOrdinarySmoothEndL2Diff432 L j hL hodd hj F η w C hη hw hwpi hC hF μ d
    (fun r=>(actualOldOrdinaryFineDifferenceSeam432 L hL F r μ w hA hS).1)
    (fun r=>(actualOldOrdinaryFineDifferenceSeam432 L hL F r μ w hA hS).2)
    (fun r z=>actualOldOrdinaryFineCellIntegrable432 L w (lt_trans hη hw) F hA r z)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySmoothEndL2DiffFromSingleStrip432
