import ActualPortTargetHeatOrderedCut432
/-! The complement of the same lower physical cut is independent
of the proof-irrelevant DecidableEq procedure, including the
Finset Boolean algebra instance itself (not only cutM entries). -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Finset
noncomputable section
set_option maxHeartbeats 550000
theorem actualPortTargetCutComplOrderedEq432(N:Side)[LinearOrder (Tx N (Fin 3))]:
    @compl (Finset (Tx N (Fin 3)))
      (@BooleanAlgebra.toCompl (Finset (Tx N (Fin 3)))
        (@Finset.booleanAlgebra (Tx N (Fin 3)) (inferInstance:Fintype (Tx N (Fin 3)))
          (fun a b=>LinearOrder.toDecidableEq a b)))
      (actualPortTargetLowerCut432 N) =
    @compl (Finset (Tx N (Fin 3)))
      (@BooleanAlgebra.toCompl (Finset (Tx N (Fin 3)))
        (@Finset.booleanAlgebra (Tx N (Fin 3)) (inferInstance:Fintype (Tx N (Fin 3)))
          (fun a b=>instDecidableEqProd a b)))
      (actualPortTargetLowerCut432 N):=by
  rw [actualPortTargetCutDecEq432 N]
end
end Paper
#print axioms Paper.actualPortTargetCutComplOrderedEq432
