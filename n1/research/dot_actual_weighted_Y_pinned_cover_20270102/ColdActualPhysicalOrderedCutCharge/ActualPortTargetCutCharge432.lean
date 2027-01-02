import ActualPortNativeChiralCharge432
import ActualPortTargetHeatOrderedCut432
import ActualPortHeatCutChargeBase432
/-! Literal physical ordered cut charge: same target spinJ and
grading give target charge C, and actual cut idempotence gives
the base affine component. No physical H needed. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 850000
variable (N:Side)[LinearOrder (Tx N (Fin 3))]
theorem actualPortTargetCutCharge432:
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    let B:=@cutM (Tx N (Fin 3)) (fun a b=>LinearOrder.toDecidableEq a b)
      (actualPortTargetLowerCut432 N)ᶜ
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    J*(B-(1-B))=C ∧ C*(1-B)=(1/2:ℝ) • (C-J):=by
  intro J B C
  have hG:B-(1-B)=spin N (Fin 3) grading:=actualPortTargetPhysicalCutGradingOrdered432 N
  have hC:J*(B-(1-B))=C:=by
    rw [hG]
    unfold J C
    rw [spin_mul,actualPortTargetChargeGrading432]
  have hB:B*B=B:=by
    unfold B
    rw [actualPortTargetCutDecEq432 N]
    exact (cutM_idp (actualPortTargetLowerCut432 N)ᶜ).isIdempotentElem.eq
  exact ⟨hC,actualPortHeatCutChargeBase432 B J C hB hC⟩
end
end Paper
#print axioms Paper.actualPortTargetCutCharge432
