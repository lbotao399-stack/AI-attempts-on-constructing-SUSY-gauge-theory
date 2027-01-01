import ActualPortRawFirstFilled432
import YM.CF.Spire.Elys
/-! Original-name coimport of the exact source-body phase theorem. Original Elys now compiled. BabyM has literal male value 1;
receiver accepts its exact numerical admission without importing heavy Vale.Honor. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire
noncomputable section
set_option maxHeartbeats 500000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalChangeMLightEq432(P:Grasp Y B e)(U:Skin m B)(M:Tulip.Male):
    changeM P U M=actualPortChangeMLight432 P U M:=rfl

theorem actualPortOriginalStartFilled432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B):
    changeM P U firstM=filled (spar j firstM U) (postC X):=by
  rw [actualPortOriginalChangeMLightEq432]
  exact actualPortRawFirstFilled432 P k U hU X

theorem actualPortOriginalStartMaleFilled432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)(M:Tulip.Male)(hM:M.val=1):
    changeM P U M=filled (spar j M U) (postC X):=by
  have hm:M=firstM:=Subtype.ext hM
  rw [hm]
  exact actualPortOriginalStartFilled432 P k U hU X
end
end Paper
#print axioms Paper.actualPortOriginalChangeMLightEq432
#print axioms Paper.actualPortOriginalStartFilled432
#print axioms Paper.actualPortOriginalStartMaleFilled432
