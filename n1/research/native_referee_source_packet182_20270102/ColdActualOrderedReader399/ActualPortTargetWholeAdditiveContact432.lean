import ActualPortAuxContactWholePoly432
import ActualPortTargetPackedCenteredRatioDirect432
import ActualPortCenteredAdditiveScale432
import ActualPortAuxBlockSecondIntegral432
import ActualPortTargetHeatAdditiveLiteral432
/-! Same finite packed centered-mass physical law for an arbitrary
whole exterior source. The ordinary lambda contact polynomial is
one fixed linear map of the original source, with exact mass scale
and all contacts (not only a roster of separated local bilinears).
No fitted comparison or nonzero interacting denominator. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)):=LinearOrder.toDecidableEq
def actualPortPhysicalWholeContact432(a:ℂ)(O:actualPortGrass432 (Tx N (Fin 3))):actualPortGrass432 (Tx N (Fin 3)):=
  ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin'
    (actualPortAuxWholeContactPoly432 (-spin N (Fin 3) actualPortTargetChargeLight432) O)
def actualPortTargetWholeAdditiveHeatIntegral432(β rCut:ℝ)(d:Site N)(u mu:ℝ)
    (W:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫U:Bkg (More N),
    let V:=actualPortNativeGaugeField432 U
    actualPortNativePackedAffineGaugeWeight432 β rCut U*(actualPortTargetAuxHeatWeight432 d u V:ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*actualPortTargetAuxHeatOperator432 d u mu V)*W U)
    ∂YM.Wilson.prior SU.group (More N)
theorem actualPortTargetWholeCenteredContactIntegral432(β rCut:ℝ)(d:Site N)(u mu:ℝ)(a:ℂ)
    (ha:a≠0)(hq:a*a*(1-((mu/(1+mu):ℝ):ℂ))=1)(hmu: -1<mu)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    let ρ:=actualPortAuxBzPair432 (actualPortAuxTop432 (n:=Tx N (Fin 3))) actualPortAuxTop432*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (-spin N (Fin 3) actualPortTargetChargeLight432))
    (actualPortAuxCopySwap432 (n:=Tx N (Fin 3))).det*
      actualPortNativeCenteredPREHeatIntegral432 β rCut d u (mu/(1+mu):ℝ) O=
      (ρ*(a^Fintype.card (Tx N (Fin 3)))⁻¹)*
      actualPortTargetWholeAdditiveHeatIntegral432 β rCut d u mu
        (fun U=>actualPortPhysicalWholeContact432 a (O U)):=by
  intro ρ
  unfold actualPortNativeCenteredPREHeatIntegral432 actualPortTargetWholeAdditiveHeatIntegral432
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with U
  dsimp only
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  let V:=actualPortNativeGaugeField432 U
  let B:Op (Tx N (Fin 3)):=(1-((mu/(1+mu):ℝ):ℂ)) • (C*actualPortTargetAuxHeatOperator432 d u 0 V)+((mu/(1+mu):ℝ):ℂ) • C
  have hC:actualPortBerezinLight432 (actualPortGrassGaussian432 (-C))≠0:=actualPortAuxNegativePhysicalReference432
  have hs:=actualPortAuxWholeContactPolyIntegral432 C B hC (O U)
  have hB:B=(1-((mu/(1+mu):ℝ):ℂ)) • (C*actualPortTargetAuxHeatOperator432 d u mu V):=by
    rw [←actualPortTargetHeatAdditiveLiteral432 d u mu hmu V C]
    change B=(1-((mu/(1+mu):ℝ):ℂ)) • (((1+mu:ℝ):ℂ) • B)
    rw [smul_smul,show (1-((mu/(1+mu):ℝ):ℂ))*((1+mu:ℝ):ℂ)=1 from by
      push_cast
      field_simp [show (1:ℂ)+(mu:ℂ)≠0 by exact_mod_cast (by linarith:1+mu≠0)]
      <;> ring,one_smul]
  rw [hB,actualPortCenteredAdditiveScale432 _ _ a ha hq] at hs
  rw [←hB] at hs
  unfold actualPortPhysicalWholeContact432
  calc
    _=(actualPortNativePackedAffineGaugeWeight432 β rCut U*(actualPortTargetAuxHeatWeight432 d u V:ℂ))*
      ((actualPortAuxCopySwap432 (n:=Tx N (Fin 3))).det*
        actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C B)*actualPortAuxFirstAlg432 (O U))) :=by
      unfold C V B
      ring
    _=_:=by rw [hs]; ring
end
end Paper
#print axioms Paper.actualPortTargetWholeCenteredContactIntegral432
