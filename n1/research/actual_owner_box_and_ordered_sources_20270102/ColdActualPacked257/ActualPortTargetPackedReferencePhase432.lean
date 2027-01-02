import ActualPortPackedReferenceCommonPhase432
import ActualPortTargetHeatOrderedCut432
/-! Literal physical spin-color slot count 12|Site| is even.
Thus original negative-J and positive-J PRE empty reference agree
on the SAME physical lower cut. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 500000
theorem actualPortTargetPackedReferencePhase432(N:Side)
    [LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]:
    let s:=actualPortTargetLowerCut432 N
    let J:=spin N (Fin 3) spinJ
    let B:=@cutM (Tx N (Fin 3)) (fun a b=>LinearOrder.toDecidableEq a b) sᶜ
    actualPortMarkedNativeFiber432 s (-J) B []=actualPortMarkedNativeFiber432 s J B []:=by
  intro s J B
  apply actualPortPackedReferenceCommonPhase432
  refine ⟨6*Fintype.card (Site N),?_⟩
  change Fintype.card ((Site N)×SpinIdx×Fin 3)=_
  rw [Fintype.card_prod,Fintype.card_prod]
  norm_num [SpinIdx]
  omega
end
end Paper
#print axioms Paper.actualPortTargetPackedReferencePhase432
