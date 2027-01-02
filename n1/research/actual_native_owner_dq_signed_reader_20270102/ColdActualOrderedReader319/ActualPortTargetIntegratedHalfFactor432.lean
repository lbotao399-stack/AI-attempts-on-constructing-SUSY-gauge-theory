import ActualPortTargetIntegratedPastRoster432
/-! Exact one-step ordered whole-half factorization at fixed finer
links, after the actual conditional two-half draw law has been
registered as the product of two whole-half latent laws. No product
of separate fields within a half, no independence of final gauge
measure, and no discarded contact term. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
variable {ΩL ΩR I J:Type*}[MeasurableSpace ΩL][MeasurableSpace ΩR][Fintype I][Fintype J]

def actualPortIntegratedPairRoster432(νL:Measure ΩL)(νR:Measure ΩR)
    (cL:ΩL→I→ℂ)(cR:ΩR→J→ℂ)
    (gL:I→actualPortGrass432 (Tx N (Fin 3)))(gR:J→actualPortGrass432 (Tx N (Fin 3))):
    actualPortGrass432 (Tx N (Fin 3)):=
  ∑i,∑j,(∫z:ΩL×ΩR,cL z.1 i*cR z.2 j ∂νL.prod νR) • (gL i*gR j)

theorem actualPortIntegratedHalfFactor432(νL:Measure ΩL)(νR:Measure ΩR)
    [IsProbabilityMeasure νL][IsProbabilityMeasure νR]
    (cL:ΩL→I→ℂ)(cR:ΩR→J→ℂ)
    (gL:I→actualPortGrass432 (Tx N (Fin 3)))(gR:J→actualPortGrass432 (Tx N (Fin 3))):
    actualPortIntegratedPairRoster432 νL νR cL cR gL gR =
      (∑i,(∫z,cL z i ∂νL) • gL i)*(∑j,(∫z,cR z j ∂νR) • gR j):=by
  unfold actualPortIntegratedPairRoster432
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hh:=integral_prod_mul (μ:=νL) (ν:=νR) (fun z=>cL z i) (fun z=>cR z j)
  rw [hh]
  simp [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm]

end
end Paper
#print axioms Paper.actualPortIntegratedHalfFactor432
