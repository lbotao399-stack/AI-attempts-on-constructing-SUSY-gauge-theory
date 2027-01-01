import ActualPortRawFirstBerezin432
import ActualPortOriginalChangeMFirstFilled432

/-! Actual original-name Elys changeM, same native first-male
unmarked Berezin quadratic and fixed reference normalization. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortOriginalRawFirstBerezin432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (ht:(spar j firstM U).trace=(Tset (CSide m B)).card):
    let N:=CSide m B
    let B0:=tickA N
    let P0:=spar j firstM U
    let C:=postC X
    let G:=B0-(1-B0)
    let D:=B0*P0+(1-B0)*(1-P0)
    actualPortBerezinLight432 (actualPortGrassGaussian432 (C*G*D))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*G))*
        star (inner ℂ (mateK N) (changeM P U firstM)) := by
  dsimp only
  rw [actualPortOriginalChangeMLightEq432]
  exact actualPortRawFirstBerezin432 P k U hU X ht
end
end Paper
#print axioms Paper.actualPortOriginalRawFirstBerezin432
