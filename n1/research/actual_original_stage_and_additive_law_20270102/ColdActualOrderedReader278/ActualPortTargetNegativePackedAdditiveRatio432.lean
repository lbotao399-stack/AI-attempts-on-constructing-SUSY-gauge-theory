import ActualPortTargetNegativePackedMassIntegralAccessor432
import ActualPortTargetPackedAdditiveRatioDirect432
/-! Full literal negative-J packed mass/heat normalized marked law
at fixed physical volume, same Wilson weight, source scalings and
actual local contact, to the actual additive target matrix CFC
integral. Empty mass carrier is identical. No fitted RG comparison. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1100000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
theorem actualPortTargetNegativePackedAdditiveRatio432(β rCut:ℝ)(d:Site N)(u mu:ℝ)(hmu: -1<mu)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))(hw:∀U,((w U).map Prod.fst).Nodup):
    let r:ℂ:=(mu/(1+mu):ℝ)
    let a:ℂ:=(Real.sqrt (1+mu):ℝ)
    let b:ℂ:=a⁻¹
    actualPortTargetNegativePackedMassIntegralAccessor432 β rCut d u r
      (fun U=>ExteriorAlgebra.map (b • (1:Op (Tx N (Fin 3)))).toLin'
        (actualPortPackedAdditivePreSource432 b w U))/
      actualPortTargetNegativePackedMassIntegralAccessor432 β rCut d u r (fun _=>1)=
    actualPortTargetAdditiveMatrixHeatIntegral432 β rCut d u mu w/
      actualPortTargetAdditiveMatrixHeatIntegral432 β rCut d u mu (fun _=>[]):=by
  intro r a b
  rw [actualPortTargetNegativePackedMassIntegralAccessor432_eq,actualPortTargetNegativePackedMassIntegralAccessor432_eq]
  have h0:(fun U:Bkg (More N)=>actualPortGrassGaussian432
      (r • spin N (Fin 3) actualPortTargetChargeLight432)*(1:actualPortGrass432 (Tx N (Fin 3))))=
      actualPortCenteredPackedSource432 r b (fun _=>1):=by
    funext U
    unfold actualPortCenteredPackedSource432
    simp only [map_one]
  rw [h0]
  exact actualPortTargetPackedAdditiveRatioDirect432 β rCut d u mu hmu w hw
end
end Paper
#print axioms Paper.actualPortTargetNegativePackedAdditiveRatio432
