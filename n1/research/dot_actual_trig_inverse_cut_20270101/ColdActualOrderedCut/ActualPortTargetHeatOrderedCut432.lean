import ActualPortTargetHeatPhysicalCutGeometry432
/-! Literal cut geometry at the same ordered Fock slot instance.
The two decidable equality procedures are extensionally equal by
Subsingleton, not different physical cut masks. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 750000
variable (N:Side)[LinearOrder (Tx N (Fin 3))]
theorem actualPortTargetCutDecEq432 :
    (fun a b : Tx N (Fin 3) => LinearOrder.toDecidableEq a b) =
      (fun a b : Tx N (Fin 3) => instDecidableEqProd a b) :=by
  funext a b
  exact Subsingleton.elim _ _
theorem actualPortTargetPhysicalCutGradingOrdered432:
    let B:=@cutM (Tx N (Fin 3)) (fun a b => LinearOrder.toDecidableEq a b)
      (actualPortTargetLowerCut432 N)ᶜ
    B-(1-B)=spin N (Fin 3) grading:=by
  dsimp only
  rw [actualPortTargetCutDecEq432 N]
  exact actualPortTargetPhysicalCutGrading432 N
theorem actualPortTargetPhysicalCutCommuteOrdered432:
    Commute (@cutM (Tx N (Fin 3)) (fun a b => LinearOrder.toDecidableEq a b)
      (actualPortTargetLowerCut432 N)ᶜ) (spin N (Fin 3) spinJ):=by
  rw [actualPortTargetCutDecEq432 N]
  exact actualPortTargetPhysicalCutCommute432 N
theorem actualPortTargetPhysicalCutSupportOrdered432(i j:Tx N (Fin 3))
    (hj:j∉actualPortTargetLowerCut432 N):
    (spin N (Fin 3) spinJ * @cutM (Tx N (Fin 3)) (fun a b => LinearOrder.toDecidableEq a b)
      (actualPortTargetLowerCut432 N)) i j=0:=by
  rw [actualPortTargetCutDecEq432 N]
  exact actualPortTargetPhysicalCutSupport432 N i j hj
end
end Paper
#print axioms Paper.actualPortTargetCutDecEq432
#print axioms Paper.actualPortTargetPhysicalCutGradingOrdered432
#print axioms Paper.actualPortTargetPhysicalCutCommuteOrdered432
#print axioms Paper.actualPortTargetPhysicalCutSupportOrdered432
