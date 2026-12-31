import B7ActualVariableSpinHistorySymbolAndPath432
import ActualFirstVariableSameXBank432
/-! Actual ordinary variable history: same newest physical step and
tail (coarse-to-fine list) determine fine and coarse bands and the
newest smoothing exponent J-1. All L^4 aliases of true finer band,
true rectangular Gram, Fourier corrector and sharp ends. Definitions
only; actual contour invertibility/rate and source replay separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.OriginalOccupiedBandBilinearPole851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
def actualHistoryBandBlockCoeff (steps:List ActualOrdinaryHistoryStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(x y:SpinSite N)
    (p:ActualOccupiedFourierPath):ActualColorBlock:=
  let route:=actualOccupiedOrderedRoute p.1 p.2
  if actualOccupiedPaperRouteEnd x.1 route=y.1 then
    (actualVariableSpinFourier steps p.1 x.2 y.2/24*
      actualOccupiedPaperAP cut x.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport U x.1 route)
  else 0

def actualHistoryBandBlockErrorCoeff (steps:List ActualOrdinaryHistoryStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):ActualColorBlock:=
  if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p.1)=y.1 then
    (actualVariableSpinFourier steps p.1.1.1 x.2 p.2*
      actualVariableSpinFourier steps p.1.2.1 p.2 y.2/(24:ℂ)^2*
      actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p.1)) •
      actualBandCappedDifference U x.1 η K p.1
  else 0

def actualHistoryBandColorTransportBank (steps:List ActualOrdinaryHistoryStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedFourierPath
  coeff:=actualHistoryBandBlockCoeff steps U cut
  lift _ _ p:=fun μ=>(stride:ℤ)*p.1 μ
  reads x _ p:=(actualOccupiedPaperReadList x.1 (actualOccupiedOrderedRoute p.1 p.2)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualHistoryBandColorErrorBank (steps:List ActualOrdinaryHistoryStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedTwoBandPaths×Fin 4
  coeff:=actualHistoryBandBlockErrorCoeff steps U cut η K
  lift _ _ p:=fun μ=>(stride:ℤ)*actualBandTotalLift p.1 μ
  reads x _ p:=(actualBandGroupedReadList x.1 p.1).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*((actualBandJoinedRoute p.1).length+
      (actualBandComparisonRoute p.1).length))
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualHistoryBandColorProjectionBank (steps:List ActualOrdinaryHistoryStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=actualHistoryBandColorTransportBank steps U cut readMap stride a
  let E:=actualHistoryBandColorErrorBank steps U cut η K readMap stride a
  ActualCountableColorPath.scale (1/2:ℂ) (ActualCountableColorPath.add
    ActualCountableColorPath.one
    (ActualCountableColorPath.mul A
       (ActualCountableColorPath.series actualBandBinomialCoefficient
          (ActualCountableColorPath.pow E))))

def actualHistoryBandProjection (steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ :=
  (1/2:ℂ) • (1+actualVariableSpinSymbol steps p)

def actualHistoryCellFineBand (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualCellSpin step.L) (ActualCellSpin step.L) ℂ :=
  fun a b => (∑ l:HistAlias step.L,
    let q := histAliasMomentum step.L p l
    Complex.exp (Complex.I*∑ i,q i*
      ((actualCellCentered step.L a.1 i-actualCellCentered step.L b.1 i:ℤ):ℂ))*
    actualHistoryBandProjection tail q a.2 b.2)/(step.L:ℂ)^4

def actualHistoryCellGram (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualCellCompression step.L) (ActualCellCompression step.L) ℂ :=
  let P := actualHistoryCellFineBand step tail p
  let H := actualHistoryBandProjection (step::tail) p
  let AF := actualFirstVariableCellAF step.L (step.J-1) p
  let AG := actualFirstVariableCellAG step.L (step.J-1) p
  AF*P*(actualFirstVariableCellAF step.L (step.J-1) (-p))ᵀ+
    AG*(1-H)*(actualFirstVariableCellAG step.L (step.J-1) (-p))ᵀ

def actualHistoryCellResolvent (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)(p:HistMomentum) :=
  (actualHistoryCellGram step tail p - ζ • 1)⁻¹

def actualHistoryCellK (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum) :=
  actualHistoryCellFineBand step tail p*
    (actualFirstVariableCellAF step.L (step.J-1) (-p))ᵀ*
    actualHistoryCellResolvent step tail 0 p

def actualHistoryCellT (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum) :=
  (1-actualHistoryBandProjection (step::tail) p)*
    (actualFirstVariableCellAG step.L (step.J-1) (-p))ᵀ*
    actualHistoryCellResolvent step tail 0 p

def actualHistoryCellEp (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum) :=
  actualHistoryCellT step tail p*actualFirstVariableCellAF step.L (step.J-1) p

def actualHistoryCellEh (step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum) :=
  actualHistoryCellK step tail p*actualFirstVariableCellAG step.L (step.J-1) p*
    actualHistoryBandProjection (step::tail) p

def actualHistoryCompressionCorrectorBank (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (ζ:ℂ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read where
  Path _ _:=LiftVector
  coeff i j z:=
    let route:=canonicalRoute (actualSpinCompressionLift step.L step.hL i j z)
    if actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite step.L i) route=
        actualSpinCompressionFineSite step.L j then
      (actualFreeEndFourier (actualHistoryCellResolvent step tail ζ) z
        (actualSpinCompressionCellIndex step.L step.hL i) (actualSpinCompressionCellIndex step.L step.hL j)*
        actualOccupiedPaperAP cut (actualSpinCompressionFineSite step.L i) route) •
      Paper.adjoint (actualOccupiedPaperTransport Vf
        (actualSpinCompressionFineSite step.L i) route)
    else 0
  lift:=actualSpinCompressionLift step.L step.hL
  reads i j z:=(actualOccupiedPaperReadList (actualSpinCompressionFineSite step.L i)
    (canonicalRoute (actualSpinCompressionLift step.L step.hL i j z))).flatMap readMap
  weight i j z:=Real.exp (a*(canonicalRoute (actualSpinCompressionLift step.L step.hL i j z)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le
def actualHistoryFreeParticleEndBank (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite N) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let x:=actualSmoothRoot step.L i.1
    let route:=canonicalRoute (actualFreeEndLift step.L step.hL j d true)
    if actualOccupiedPaperRouteEnd x route=j.1 then
      (actualFreeEndFourier (actualHistoryCellEp step tail) d i.2
        (actualFineCellIndex step.L step.hL j)*actualOccupiedPaperAP cut x route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn x route)
    else 0
  lift i j d:=actualFreeEndLift step.L step.hL j d true
  reads i j d:=(actualOccupiedPaperReadList (actualSmoothRoot step.L i.1)
    (canonicalRoute (actualFreeEndLift step.L step.hL j d true))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift step.L step.hL j d true)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualHistoryFreeHoleEndBank (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let route:=canonicalRoute (actualFreeEndLift step.L step.hL i d false)
    if actualOccupiedPaperRouteEnd i.1 route=actualSmoothRoot step.L j.1 then
      (actualFreeEndFourier (actualHistoryCellEh step tail) d
        (actualFineCellIndex step.L step.hL i) j.2*actualOccupiedPaperAP cut i.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn i.1 route)
    else 0
  lift i j d:=actualFreeEndLift step.L step.hL i d false
  reads i j d:=(actualOccupiedPaperReadList i.1
    (canonicalRoute (actualFreeEndLift step.L step.hL i d false))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift step.L step.hL i d false)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le


end Step17Source.Occupied.Marked.VariableHistory
