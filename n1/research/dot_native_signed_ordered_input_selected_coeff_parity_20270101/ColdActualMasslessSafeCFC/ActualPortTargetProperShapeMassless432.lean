import ActualPortTargetProperShapeHeat432
/-! Exact same target massless overlap covariance at selected AP cut. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.CF.SU YM.Lattice Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 700000
variable {N:Side}
theorem actualPortTargetShapeMassless432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)
    (U:Bkg (More N))(d:Site N)
    (hs:Safe (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))):
    twist (actualPortNativeShapeRealCut432 N a S d)
      (actualPortMatrixCFCOverlap432 d (actualPortTargetFineLink432 (actualPortNativeGaugeField432 U)))=
      actualPortMatrixCFCOverlap432 d (actualPortTargetFineLink432 (actualPortNativeGaugeField432 (stir inert a U))):=by
  have hH:twist (actualPortNativeShapeRealCut432 N a S d) (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))=
    actualPortTargetFineH432 d (actualPortNativeGaugeField432 (stir inert a U)):=
    actualPortNativeShapeMatrixHermitian432 a S h U d
  have hs':Safe (actualPortTargetFineH432 d (actualPortNativeGaugeField432 (stir inert a U))):=by
    rw [←hH]
    exact hs.twisted _
  unfold actualPortMatrixCFCOverlap432
  change twist _ ((1/2:ℝ) • (1+spin N (Fin 3) grading*
    cfc Real.sign (actualPortTargetFineH432 d (actualPortNativeGaugeField432 U))))=
    (1/2:ℝ) • (1+spin N (Fin 3) grading*
      cfc Real.sign (actualPortTargetFineH432 d (actualPortNativeGaugeField432 (stir inert a U))))
  simp only [map_smul,map_add,map_one,map_mul,actualPortNativeShapeRealGrading432 a S h d]
  rw [←actualPortTargetPolarityCFC432 hs,actualPortColorChangePolar432 _ _ hs,hH,actualPortTargetPolarityCFC432 hs']
end
end Paper
#print axioms Paper.actualPortTargetShapeMassless432
