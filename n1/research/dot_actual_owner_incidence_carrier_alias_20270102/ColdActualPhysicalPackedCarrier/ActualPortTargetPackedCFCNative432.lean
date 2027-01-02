import ActualPortHeatPackedCFCRead432
import ActualPortTargetHeatPairedCFC432
import ActualPortTargetHeatPhysicalCut432
import ActualPortTargetHeatOrderedCut432
import ActualPortTargetHeatTraceZero432
/-! Exact generic CFC packed marked proof specialized by term inference
to the SAME literal doubled physical raw U and AP cut d, with true
physical spinJ, fixed cut reference and complete actual H paired list.
The resulting proposition uses the literal generic affine CFC kernel;
a separate physical target kernel equality renames it as C D0.
No fitted mass or continuum comparison. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetPackedCFCNative432(U:Bkg (More N))(d:Site N)(s:ℝ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  let V:=actualPortNativeGaugeField432 U
  let H:=actualPortTargetFineH432 d V
  let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
  let cut:=actualPortTargetLowerCut432 N
  let hD:=actualPortTargetHeatQuaternionicData432 U d
  let hU:=actualPortTargetPhysicalSpinJUnit432 N
  let hR:=actualPortTargetHeatPairedCFC432 U d
  let L:=Classical.choose hR
  let hL:=Classical.choose_spec hR
  let v:Site N→Vect:=fun _=>basisKet (0:Aux)
  actualPortHeatPackedCFCRead432 cut H J hD.1 (actualPortTargetHeatTraceZero432 d V)
    hD.2.1 hD.2.2.1
    (by
      first
      | exact hD.2.2.2.1
      | rw [actualPortTargetCutDecEq432 N]
        exact hD.2.2.2.1)
    (by
      first
      | exact hU.1
      | rw [actualPortTargetCutDecEq432 N]
        exact hU.1)
    (by
      try dsimp only
      rw [actualPortTargetCutDecEq432 N]
      exact actualPortTargetPhysicalCutCommute432 N)
    (by
      try dsimp only
      rw [actualPortTargetCutDecEq432 N]
      exact actualPortTargetPhysicalCutRef432 N)
    (by
      intro i j hj
      change j∉actualPortTargetLowerCut432 N at hj
      change (spin N (Fin 3) spinJ * @cutM (Tx N (Fin 3)) (fun a b=>LinearOrder.toDecidableEq a b)
        (actualPortTargetLowerCut432 N)) i j=0
      exact actualPortTargetPhysicalCutSupportOrdered432 N i j hj)
    (actualPortTargetHermitianPairTranspose432 U d v (by intro x;simp [v,basisKet]))
    L hL.1 hL.2.1 hL.2.2 s O
end
end Paper
#print axioms Paper.actualPortTargetPackedCFCNative432
