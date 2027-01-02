import ActualPortTargetProperShapeWholeIntegral432
/-! Actual physical heat and ordinary normalized arbitrary marked
polynomials covary by the SAME selected proper shape, same gauge
measure and Wilson/heat scalar. Same empty normalization, totalized
ratio. No actual fitted label or comparison assumption. -/
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.WilsonStartup YM.Ac YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.CF.Dial YM.CF.Brace YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.Lattice Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 700000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
theorem actualPortTargetShapeAuxNormalized432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)
    (β r u m:ℝ)(d:Site N)(F:TargetNativeGaugeField (N*2)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortTargetAuxWholeIntegral432 β r u m d (actualPortTargetShapeMarked432 a S d F)/
      actualPortTargetAuxWholeIntegral432 β r u m d (fun _=>1)=
    actualPortTargetAuxWholeIntegral432 β r u m d F/
      actualPortTargetAuxWholeIntegral432 β r u m d (fun _=>1):=by
  rw [actualPortTargetShapeAuxWhole432 a S h β r u m d F]

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
theorem actualPortTargetShapeOrdinaryNormalized432(P:Grasp Y B e)
    (a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)(β r:ℝ)(hr:0<r)
    (hR:∀(K:Side)(U:Bkg K),(∀p:Face (ZMod K.val),SU.group.chord (faceValue U p)<r)→Guard U e)
    (d:Site (CSide m B))(F:TargetNativeGaugeField (CSide m B*2)→actualPortGrass432 (Tx (CSide m B) (Fin 3))):
    actualPortTargetOrdinaryWholeIntegral432 β r d (actualPortTargetShapeMarked432 a S d F)/
      actualPortTargetOrdinaryWholeIntegral432 β r d (fun _=>1)=
    actualPortTargetOrdinaryWholeIntegral432 β r d F/
      actualPortTargetOrdinaryWholeIntegral432 β r d (fun _=>1):=by
  rw [actualPortTargetShapeOrdinaryWhole432 P a S h β r hr hR d F]
end
end Paper
#print axioms Paper.actualPortTargetShapeAuxNormalized432
#print axioms Paper.actualPortTargetShapeOrdinaryNormalized432
