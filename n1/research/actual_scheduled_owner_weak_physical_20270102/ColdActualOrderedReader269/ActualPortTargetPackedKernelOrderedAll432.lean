import ActualPortTargetPackedKernelOrdered432
/-! Same literal physical named thermal kernel, now all ordered
DecidableEq-induced matrix identity/CFC operations of the generic
native packed slot. Proof-irrelevant DecEq rebind, no changed cut. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1300000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
local instance packedSlotEq : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq

theorem actualPortTargetPackedKernelOrderedAll432(U:Bkg (More N))(d:Site N)(u:ℝ):
    let V:=actualPortNativeGaugeField432 U
    let H:=actualPortTargetFineH432 d V
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    let B:=cutM (actualPortTargetLowerCut432 N)ᶜ
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    J*(B-(1-B))=C ∧
    C*(1-B)+J*((1/2:ℝ) • ((1:Op (Tx N (Fin 3)))+cfc (fun x:ℝ=>Real.tanh ((u/2)*x)) H))=
      C*actualPortTargetAuxHeatOperator432 d u 0 V:=by
  dsimp only
  have hde:(packedSlotEq (N:=N))=(fun a b:Tx N (Fin 3)=>instDecidableEqProd a b):=by
    funext a b;exact Subsingleton.elim _ _
  try rw [hde]
  have h:=actualPortTargetPackedKernel432 U d u
  rw [actualPortTargetCutDecEq432 N] at h
  exact h

theorem actualPortTargetPackedWeightTimeOrderedAll432(U:Bkg (More N))(d:Site N)(u:ℝ):
    Real.exp ((trace (cfc (fun x:ℝ=>Real.log (Real.cosh ((u/2)*x)))
      (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)))).re/2)=
      actualPortTargetAuxHeatWeight432 d u (actualPortNativeGaugeField432 U):=by
  have hde:(packedSlotEq (N:=N))=(fun a b:Tx N (Fin 3)=>instDecidableEqProd a b):=by
    funext a b;exact Subsingleton.elim _ _
  try rw [hde]
  exact actualPortTargetPackedWeightTime432 U d u
end
end Paper
#print axioms Paper.actualPortTargetPackedKernelOrderedAll432
#print axioms Paper.actualPortTargetPackedWeightTimeOrderedAll432
