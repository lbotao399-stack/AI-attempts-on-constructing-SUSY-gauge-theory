import ActualPortTargetPackedKernel432
import ActualPortTargetHeatOrderedCompl432
/-! Same exact p244 literal physical kernel with the actual ORDERED
Finset complement used by the native packed reader. The only change
is the proof-irrelevant DecidableEq procedure of the same cut. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option maxHeartbeats 900000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortTargetPackedKernelOrdered432(U:Bkg (More N))(d:Site N)(u:ℝ):
    let V:=actualPortNativeGaugeField432 U
    let H:=actualPortTargetFineH432 d V
    let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
    let B:=@cutM (Tx N (Fin 3)) (fun a b=>LinearOrder.toDecidableEq a b)
      (@compl (Finset (Tx N (Fin 3)))
        (@BooleanAlgebra.toCompl (Finset (Tx N (Fin 3)))
          (@Finset.booleanAlgebra (Tx N (Fin 3)) (inferInstance:Fintype (Tx N (Fin 3)))
            (fun a b=>LinearOrder.toDecidableEq a b)))
        (actualPortTargetLowerCut432 N))
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    J*(B-(1-B))=C ∧
    C*(1-B)+J*((1/2:ℝ) • ((1:Op (Tx N (Fin 3)))+cfc (fun x:ℝ=>Real.tanh ((u/2)*x)) H))=
      C*actualPortTargetAuxHeatOperator432 d u 0 V:=by
  dsimp only
  rw [actualPortTargetCutComplOrderedEq432 N]
  exact actualPortTargetPackedKernel432 U d u
end
end Paper
#print axioms Paper.actualPortTargetPackedKernelOrdered432
