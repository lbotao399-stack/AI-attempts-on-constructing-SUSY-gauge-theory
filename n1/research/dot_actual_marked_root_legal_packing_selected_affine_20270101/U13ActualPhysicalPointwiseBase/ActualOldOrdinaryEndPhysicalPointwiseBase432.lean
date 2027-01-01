import ActualOldOrdinaryEndAliasSymbolCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval
set_option maxHeartbeats 1200000
theorem actualOldOrdinaryEndPhysicalPointwise432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C:ℝ)(hη:0<η)(hw:η<w)
    (hC:0≤C)(hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l)
    (r:ActualOldOrdinaryFineCell432 L)
    (hA:DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hS:ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w)
    (d:LiftVector):
    ‖actualOldOrdinaryEndAliasPhysical432 L F r d‖≤
      (Real.exp (4*w)*C*(∑' z:ℤ,actualHistIntegerWeight432 z)^4)*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))/((L:ℝ)*Real.sqrt L):=by
  let C0:=Real.exp (4*w)*C*(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  have hw0:0≤w:=by linarith
  have hC0:0≤C0:=by dsimp [C0];positivity
  have hB:∀p∈actualHistoryComplexBox432 w,‖actualOldOrdinaryEndAliasSymbol432 L F r p‖≤C0/((L:ℝ)*Real.sqrt L):=by
    intro p hp
    exact actualOldOrdinaryAliasInversePrice432 L j hL hodd (by omega) p (fun l=>F p l r.2) r.1 w C
      hw0 hC (fun i=>(hp i).2.le) (fun l=>hF p hp l r.2)
  have h:=actualOldOrdinaryComplexCoverDecay432 (actualOldOrdinaryEndAliasSymbol432 L F r)
      η w (C0/((L:ℝ)*Real.sqrt L)) hη hw (by positivity) hA hS hB d
  unfold actualOldOrdinaryEndAliasPhysical432
  calc
    _≤(C0/((L:ℝ)*Real.sqrt L))*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=h
    _=_:=by dsimp [C0];ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryEndPhysicalPointwise432
