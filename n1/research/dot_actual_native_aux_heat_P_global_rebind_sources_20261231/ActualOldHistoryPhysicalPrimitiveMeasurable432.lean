import ActualOldHistoryPhysicalCell432
import ActualOldVariablePhysicalPrimitiveMeasurable432

/-! Borel primitive same actual OLD cumulative spin filter and
true free cell end/corrector. Fourier constants fixed for this
true history and contour parameter; physical path values from
same actual held field, no numerical-zero path deletion. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Z:Type}[MeasurableSpace Z]
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)

theorem actualOldHistoryBandBlockMeasurable432(cut:Paper.Lattice N)(x y:SpinSite N)
    (p:ActualOccupiedFourierPath)(c d:Fin 3):
    Measurable (fun z=>actualOldHistoryBandBlockCoeff432 hs (U z) cut x y p c d):=by
  unfold actualOldHistoryBandBlockCoeff432
  dsimp only
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOccupiedTransportAdjointEntry_measurable432 U hU x.1
      (actualOccupiedOrderedRoute p.1 p.2) c d)
  · exact measurable_const

theorem actualOldHistoryBandErrorMeasurable432(cut:Paper.Lattice N)(η K:ℝ)(x y:SpinSite N)
    (p:ActualOccupiedTwoBandPaths×Fin 4)(c d:Fin 3):
    Measurable (fun z=>actualOldHistoryBandErrorCoeff432 hs (U z) cut η K x y p c d):=by
  unfold actualOldHistoryBandErrorCoeff432
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualBandCappedDifferenceEntry_measurable432 U hU x.1 η K p.1 c d)
  · exact measurable_const

theorem actualOldHistoryCellCorrectorMeasurable432(ζ:ℂ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(i j:SpinCompression N M)
    (p:LiftVector)(c d:Fin 3):
    Measurable (fun z=>(actualOldHistoryCellCorrectorBank432 hs s ζ (U z) cut readMap a).coeff i j p c d):=by
  unfold actualOldHistoryCellCorrectorBank432
  dsimp only
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOccupiedTransportAdjointEntry_measurable432 U hU
      (actualSpinCompressionFineSite s.L i)
      (canonicalRoute (actualSpinCompressionLift s.L s.positive i j p)) c d)
  · exact measurable_const

theorem actualOldHistoryFreeParticleMeasurable432(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(i:SpinSite M)(j:SpinSite N)
    (p:LiftVector)(c d:Fin 3):
    Measurable (fun z=>(actualOldHistoryFreeParticleEndBank432 hs s (U z) cut readMap a).coeff i j p c d):=by
  unfold actualOldHistoryFreeParticleEndBank432
  dsimp only
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOccupiedTransportAdjointEntry_measurable432 U hU
      (actualSmoothRoot s.L i.1) (canonicalRoute (actualFreeEndLift s.L s.positive j p true)) c d)
  · exact measurable_const

theorem actualOldHistoryFreeHoleMeasurable432(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)(i:SpinSite N)(j:SpinSite M)
    (p:LiftVector)(c d:Fin 3):
    Measurable (fun z=>(actualOldHistoryFreeHoleEndBank432 hs s (U z) cut readMap a).coeff i j p c d):=by
  unfold actualOldHistoryFreeHoleEndBank432
  dsimp only
  split
  · simp only [Matrix.smul_apply,smul_eq_mul]
    exact measurable_const.mul (actualOccupiedTransportAdjointEntry_measurable432 U hU
      i.1 (canonicalRoute (actualFreeEndLift s.L s.positive i p false)) c d)
  · exact measurable_const

end
end Step17Source.Occupied.Marked
