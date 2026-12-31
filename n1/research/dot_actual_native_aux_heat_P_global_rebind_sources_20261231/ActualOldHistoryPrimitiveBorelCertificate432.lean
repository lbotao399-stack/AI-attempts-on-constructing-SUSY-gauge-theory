import ActualOldFixedPhysicalPathBorel432

/-! Instantiate exact fixed-label Borel certificate at actual
cumulative physical spin primitives and current variable smooth
column, same true fields and numerical constants. The bank read
is literally the source just constructed; no replacement value. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Z:Type}[MeasurableSpace Z]
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cut:Paper.Lattice N)(readMap:(Paper.Lattice N×Fin 4)→List Read)
variable (stride:ℕ)(a η K:ℝ)(ζ:ℂ)
variable (z0:Z)

/-- The physical path fields use exactly the current actual
numbered primitive roster; their lift at z0 is independent
of U, their reads are actual same role for every z. -/
def actualOldHistoryTransportBorel432:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read where
  Path:=(actualOldHistoryBandTransportBank432 hs (U z0) cut readMap stride a).Path
  coeff z:=(actualOldHistoryBandTransportBank432 hs (U z) cut readMap stride a).coeff
  lift:=(actualOldHistoryBandTransportBank432 hs (U z0) cut readMap stride a).lift
  reads z:=(actualOldHistoryBandTransportBank432 hs (U z) cut readMap stride a).reads
  weight z:=(actualOldHistoryBandTransportBank432 hs (U z) cut readMap stride a).weight
  weight_nonneg z:=(actualOldHistoryBandTransportBank432 hs (U z) cut readMap stride a).weight_nonneg
  measurableCoeff i j p c d:=actualOldHistoryBandBlockMeasurable432 U hU hs cut i j p c d

def actualOldHistoryErrorBorel432:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read where
  Path:=(actualOldHistoryBandErrorBank432 hs (U z0) cut η K readMap stride a).Path
  coeff z:=(actualOldHistoryBandErrorBank432 hs (U z) cut η K readMap stride a).coeff
  lift:=(actualOldHistoryBandErrorBank432 hs (U z0) cut η K readMap stride a).lift
  reads z:=(actualOldHistoryBandErrorBank432 hs (U z) cut η K readMap stride a).reads
  weight z:=(actualOldHistoryBandErrorBank432 hs (U z) cut η K readMap stride a).weight
  weight_nonneg z:=(actualOldHistoryBandErrorBank432 hs (U z) cut η K readMap stride a).weight_nonneg
  measurableCoeff i j p c d:=actualOldHistoryBandErrorMeasurable432 U hU hs cut η K i j p c d

def actualOldHistoryProjectionBorel432:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistoryTransportBorel432 U hU hs cut readMap stride a z0
  let E:=actualOldHistoryErrorBorel432 U hU hs cut readMap stride a η K z0
  ((ActualOldFixedPathBorel432.constant ActualCountableColorPath.one).add
    (A.mul (ActualOldFixedPathBorel432.series (fun n _=>actualBandBinomialCoefficient n)
      (fun _=>measurable_const) (ActualOldFixedPathBorel432.pow E)))).scale
      (fun _=>1/2) measurable_const

def actualOldHistoryCurrentSmoothBorel432:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read where
  Path:=(actualFirstVariableSmoothColorColumnBank (M:=M) s.L s.m (U z0) cut readMap stride a).Path
  coeff z:=(actualFirstVariableSmoothColorColumnBank s.L s.m (U z) cut readMap stride a).coeff
  lift:=(actualFirstVariableSmoothColorColumnBank s.L s.m (U z0) cut readMap stride a).lift
  reads z:=(actualFirstVariableSmoothColorColumnBank s.L s.m (U z) cut readMap stride a).reads
  weight z:=(actualFirstVariableSmoothColorColumnBank s.L s.m (U z) cut readMap stride a).weight
  weight_nonneg z:=(actualFirstVariableSmoothColorColumnBank s.L s.m (U z) cut readMap stride a).weight_nonneg
  measurableCoeff i j p c d:=actualFirstVariableSmoothEntry_measurable432 U hU
    s.L s.m cut readMap stride a i j p c d

def actualOldHistoryCorrectorBorel432:ActualOldFixedPathBorel432 Z (SpinCompression N M) (SpinCompression N M) Read where
  Path:=(actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ (U z0) cut readMap a).Path
  coeff z:=(actualOldHistoryCellCorrectorBank432 hs s ζ (U z) cut readMap a).coeff
  lift:=(actualOldHistoryCellCorrectorBank432 hs s ζ (U z0) cut readMap a).lift
  reads z:=(actualOldHistoryCellCorrectorBank432 hs s ζ (U z) cut readMap a).reads
  weight z:=(actualOldHistoryCellCorrectorBank432 hs s ζ (U z) cut readMap a).weight
  weight_nonneg z:=(actualOldHistoryCellCorrectorBank432 hs s ζ (U z) cut readMap a).weight_nonneg
  measurableCoeff i j p c d:=actualOldHistoryCellCorrectorMeasurable432 U hU hs s ζ cut readMap a i j p c d

def actualOldHistoryParticleEndBorel432:ActualOldFixedPathBorel432 Z (SpinSite M) (SpinSite N) Read where
  Path:=(actualOldHistoryFreeParticleEndBank432 (M:=M) hs s (U z0) cut readMap a).Path
  coeff z:=(actualOldHistoryFreeParticleEndBank432 hs s (U z) cut readMap a).coeff
  lift:=(actualOldHistoryFreeParticleEndBank432 hs s (U z0) cut readMap a).lift
  reads z:=(actualOldHistoryFreeParticleEndBank432 hs s (U z) cut readMap a).reads
  weight z:=(actualOldHistoryFreeParticleEndBank432 hs s (U z) cut readMap a).weight
  weight_nonneg z:=(actualOldHistoryFreeParticleEndBank432 hs s (U z) cut readMap a).weight_nonneg
  measurableCoeff i j p c d:=actualOldHistoryFreeParticleMeasurable432 U hU hs s cut readMap a i j p c d

def actualOldHistoryHoleEndBorel432:ActualOldFixedPathBorel432 Z (SpinSite N) (SpinSite M) Read where
  Path:=(actualOldHistoryFreeHoleEndBank432 (M:=M) hs s (U z0) cut readMap a).Path
  coeff z:=(actualOldHistoryFreeHoleEndBank432 hs s (U z) cut readMap a).coeff
  lift:=(actualOldHistoryFreeHoleEndBank432 hs s (U z0) cut readMap a).lift
  reads z:=(actualOldHistoryFreeHoleEndBank432 hs s (U z) cut readMap a).reads
  weight z:=(actualOldHistoryFreeHoleEndBank432 hs s (U z) cut readMap a).weight
  weight_nonneg z:=(actualOldHistoryFreeHoleEndBank432 hs s (U z) cut readMap a).weight_nonneg
  measurableCoeff i j p c d:=actualOldHistoryFreeHoleMeasurable432 U hU hs s cut readMap a i j p c d

theorem actualOldHistoryProjectionBorelBank432(z:Z):
    (actualOldHistoryProjectionBorel432 U hU hs cut readMap stride a η K z0).bank z=
      actualOldHistoryBandProjectionBank432 hs (U z) cut η K readMap stride a:=by
  -- same finite shape for every selected power; series retains exponents
  unfold actualOldHistoryProjectionBorel432 actualOldHistoryBandProjectionBank432
  ext <;> simp [ActualOldFixedPathBorel432.bank,ActualOldFixedPathBorel432.scale,
    ActualOldFixedPathBorel432.add,ActualOldFixedPathBorel432.mul,
    ActualOldFixedPathBorel432.series,ActualOldFixedPathBorel432.constant,
    ActualOldFixedPathBorel432.pow_bank,actualOldHistoryTransportBorel432,
    actualOldHistoryErrorBorel432]

end
end Step17Source.Occupied.Marked
