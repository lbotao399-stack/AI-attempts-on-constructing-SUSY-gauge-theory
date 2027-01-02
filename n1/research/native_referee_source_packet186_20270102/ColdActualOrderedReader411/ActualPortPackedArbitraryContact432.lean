import ActualPortPackedArbitraryScalar432
import ActualPortTargetWholeContactRatio432
/-! Actual common arbitrary scalar (including the literal original
terminal primal/cabin) weighted packed PRE to full ordinary contact,
same empty denominator, at the actual unshifted heat operator. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortPackedArbitraryOrdinaryIntegral432(d:Site N)(u:ℝ)
    (F:Bkg (More N)→ℂ)(O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫U:Bkg (More N),F U*
    (actualPortTargetAuxHeatWeight432 d u (actualPortNativeGaugeField432 U):ℂ)*
    actualPortBerezinLight432 (actualPortGrassGaussian432
      (C*actualPortTargetAuxHeatOperator432 d u 0 (actualPortNativeGaugeField432 U))*O U)
      ∂YM.Wilson.prior SU.group (More N)
theorem actualPortPackedArbitraryContactEq432(d:Site N)(u:ℝ)
    (F:Bkg (More N)→ℂ)(O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    let C:=spin N (Fin 3) actualPortTargetChargeLight432
    let ρ:=actualPortAuxBzPair432 (actualPortAuxTop432 (n:=Tx N (Fin 3))) actualPortAuxTop432*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (-C))
    (actualPortAuxCopySwap432 (n:=Tx N (Fin 3))).det*actualPortPackedArbitraryPREIntegral432 d u F O=
      ρ*actualPortPackedArbitraryOrdinaryIntegral432 d u F (fun U=>actualPortAuxWholeContactPoly432 (-C) (O U)):=by
  intro C ρ
  unfold actualPortPackedArbitraryPREIntegral432 actualPortPackedArbitraryOrdinaryIntegral432
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with U
  dsimp only
  have hs:=actualPortAuxWholeContactPolyIntegral432 C (C*actualPortTargetAuxHeatOperator432 d u 0
    (actualPortNativeGaugeField432 U)) actualPortAuxNegativePhysicalReference432 (O U)
  calc
    _=(F U*(actualPortTargetAuxHeatWeight432 d u (actualPortNativeGaugeField432 U):ℂ))*
      ((actualPortAuxCopySwap432 (n:=Tx N (Fin 3))).det*
        actualPortBerezinLight432 (actualPortGrassGaussian432
          (actualPortAuxPreKernel432 C (C*actualPortTargetAuxHeatOperator432 d u 0 (actualPortNativeGaugeField432 U)))*
          actualPortAuxFirstAlg432 (O U))):=by ring
    _=_:=by rw [hs];unfold ρ;ring
theorem actualPortPackedArbitraryContactRatio432(d:Site N)(u:ℝ)
    (F:Bkg (More N)→ℂ)(O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortPackedArbitraryIntegral432 d (u/2) F O/actualPortPackedArbitraryIntegral432 d (u/2) F (fun _=>1)=
      actualPortPackedArbitraryOrdinaryIntegral432 d u F
        (fun U=>actualPortAuxWholeContactPoly432 (-spin N (Fin 3) actualPortTargetChargeLight432) (O U))/
      actualPortPackedArbitraryOrdinaryIntegral432 d u F (fun _=>1):=by
  rw [actualPortPackedArbitraryRatio432]
  have h:=actualPortPackedArbitraryContactEq432 d u F O
  have h0:=actualPortPackedArbitraryContactEq432 d u F (fun _=>1)
  dsimp only at h h0
  have h₁:actualPortAuxWholeContactPoly432 (-spin N (Fin 3) actualPortTargetChargeLight432)
      (1:actualPortGrass432 (Tx N (Fin 3)))=1:=
    actualPortAuxWholeContactOne432 _ actualPortAuxNegativePhysicalReference432
  simp_rw [h₁] at h0
  rw [←mul_div_mul_left _ _ (actualPortAuxCopySwapDet432 (n:=Tx N (Fin 3))),h,h0]
  exact mul_div_mul_left _ _ (mul_ne_zero (actualPortAuxBzBlockTopNonzero432 (n:=Tx N (Fin 3)))
    (actualPortAuxNegativePhysicalReference432 (N:=N)))
end
end Paper
#print axioms Paper.actualPortPackedArbitraryContactEq432
#print axioms Paper.actualPortPackedArbitraryContactRatio432
