import ActualPortOriginalChangeMFirstFilled432
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
noncomputable section
set_option maxHeartbeats 450000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
theorem actualPortNativeFirstFilledFrameExact432(P:Grasp Y B e)(hp:P.roundZ≤(CSide m B).val)(X:Sheen m B)
    (U:Skin m B)(hU:Guard U e):
    changeM P U firstM=filled (portW (helix (CSide m B)).symm (Phase.lens m B (northZ m B) U)) (postC X):=
  (actualPortOriginalStartFilled432 P hp U hU X).trans
    (congrArg (fun A=>filled A (postC X)) (frame_init P.topB P.baseY (P.couture hp firstM) hU))
end
end Paper
#print axioms Paper.actualPortNativeFirstFilledFrameExact432
