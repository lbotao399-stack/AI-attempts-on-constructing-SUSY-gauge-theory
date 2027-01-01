import ActualPortRawFirstTargetCut432
import ActualPortWilsonWeightLight432
import ActualPortDoubledNativeLinks432

/-! Actual native Skin is the doubled target gauge field. Combine exact
standard Wilson weight, literal two-link mapping and original finite
ordinary Elys Gaussian. The explicit face-count and reference constants
are the only global factors; no per-configuration division. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 900000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

theorem actualPortRawFirstSkinLinks432 (U:Skin m B):
    actualPortNativeGaugeField432 (links U)=
      actualPortTargetFineLink432 (actualPortNativeGaugeField432 U):=
  actualPortDoubledNativeLinks432 U

theorem actualPortRawFirstWilsonIntegrand432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (ht:(spar j firstM U).trace=(Tset (CSide m B)).card)
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    (β:ℝ)(c:TargetMatrixSU2→ℝ)(d:Site (CSide m B)):
    let N:=CSide m B
    let M:=Domain m B
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let D:=(frame actualPortRealColorHom432 (links U) d).overlap
    let K:ℝ:=Real.exp (β*(Fintype.card (YM.Lattice.Face (ZMod M.val)):ℝ))
    let w:ℝ:=YM.Wilson.bare β U*(∏ p:YM.Lattice.Face (ZMod M.val),
      c (actualPortSU2MatrixEquiv432 (YM.Lattice.faceValue U p)))
    (actualPortTargetWilsonWeight432 β c (actualPortNativeGaugeField432 U):ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*D))=
      ((K:ℂ)*actualPortBerezinLight432 (actualPortGrassGaussian432 C))*
      ((w:ℂ)*star (inner ℂ (mateK N) (changeM P U firstM))) := by
  dsimp only
  rw [actualPortNativeWilsonWeight432 β c U,actualPortRawFirstTargetCut432 P k U hU X ht d]
  push_cast
  ring

end
end Paper
#print axioms Paper.actualPortRawFirstSkinLinks432
#print axioms Paper.actualPortRawFirstWilsonIntegrand432
