import ActualOldHistoryPhysicalBand432
import ActualFirstVariableSameXBank432

/-! Actual original OLD cumulative free cell symbol: current one-step
variable smooth column, incoming history hs and outgoing hs++[s].
True centered L^4 aliases and opposite momentum transpose, not
independent fitted Gram or one-step M=1 band. Corrector and
direct particle/hole end coefficients from this same cell.
Source-only; analytic strip/contour and true selected finite labels
separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)

def actualOldHistoryCellFineBand432(p:HistMomentum):
    Matrix (ActualCellSpin s.L) (ActualCellSpin s.L) ℂ:=
  fun a b=>(∑l:HistAlias s.L,
    let q:=histAliasMomentum s.L p l
    Complex.exp (Complex.I*∑i,q i*
      ((actualCellCentered s.L a.1 i-actualCellCentered s.L b.1 i:ℤ):ℂ))*
    actualOldHistoryBandProjection432 hs q a.2 b.2)/(s.L:ℂ)^4

def actualOldHistoryCellCoarseBand432(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  actualOldHistoryBandProjection432 (hs++[s]) p

def actualOldHistoryCellGram432(p:HistMomentum):
    Matrix (ActualCellCompression s.L) (ActualCellCompression s.L) ℂ:=
  let AF:=actualFirstVariableCellAF s.L s.m p
  let AG:=actualFirstVariableCellAG s.L s.m p
  let P:=actualOldHistoryCellFineBand432 hs s p
  let H:=actualOldHistoryCellCoarseBand432 hs s p
  AF*P*(actualFirstVariableCellAF s.L s.m (-p))ᵀ +
    AG*(1-H)*(actualFirstVariableCellAG s.L s.m (-p))ᵀ

def actualOldHistoryCellResolvent432(ζ:ℂ)(p:HistMomentum):
    Matrix (ActualCellCompression s.L) (ActualCellCompression s.L) ℂ:=
  (actualOldHistoryCellGram432 hs s p - ζ • 1)⁻¹

def actualOldHistoryCellK432(p:HistMomentum):=
  actualOldHistoryCellFineBand432 hs s p*(actualFirstVariableCellAF s.L s.m (-p))ᵀ*
    actualOldHistoryCellResolvent432 hs s 0 p
def actualOldHistoryCellT432(p:HistMomentum):=
  (1-actualOldHistoryCellCoarseBand432 hs s p)*(actualFirstVariableCellAG s.L s.m (-p))ᵀ*
    actualOldHistoryCellResolvent432 hs s 0 p
def actualOldHistoryCellEp432(p:HistMomentum):=
  actualOldHistoryCellT432 hs s p*actualFirstVariableCellAF s.L s.m p
def actualOldHistoryCellEh432(p:HistMomentum):=
  actualOldHistoryCellK432 hs s p*actualFirstVariableCellAG s.L s.m p*
    actualOldHistoryCellCoarseBand432 hs s p

def actualOldHistoryCellCorrectorBank432(ζ:ℂ)
    (Vf:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read where
  Path _ _:=LiftVector
  coeff i j z:=
    let route:=canonicalRoute (actualSpinCompressionLift s.L s.positive i j z)
    if actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite s.L i) route=
        actualSpinCompressionFineSite s.L j then
      (actualFreeEndFourier (actualOldHistoryCellResolvent432 hs s ζ) z
        (actualSpinCompressionCellIndex s.L s.positive i) (actualSpinCompressionCellIndex s.L s.positive j)*
        actualOccupiedPaperAP cut (actualSpinCompressionFineSite s.L i) route) •
      Paper.adjoint (actualOccupiedPaperTransport Vf
        (actualSpinCompressionFineSite s.L i) route)
    else 0
  lift:=actualSpinCompressionLift s.L s.positive
  reads i j z:=(actualOccupiedPaperReadList (actualSpinCompressionFineSite s.L i)
    (canonicalRoute (actualSpinCompressionLift s.L s.positive i j z))).flatMap readMap
  weight i j z:=Real.exp (a*(canonicalRoute (actualSpinCompressionLift s.L s.positive i j z)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldHistoryFreeParticleEndBank432
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite N) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let x:=actualSmoothRoot s.L i.1
    let route:=canonicalRoute (actualFreeEndLift s.L s.positive j d true)
    if actualOccupiedPaperRouteEnd x route=j.1 then
      (actualFreeEndFourier (actualOldHistoryCellEp432 hs s) d i.2
        (actualFineCellIndex s.L s.positive j)*actualOccupiedPaperAP cut x route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn x route)
    else 0
  lift i j d:=actualFreeEndLift s.L s.positive j d true
  reads i j d:=(actualOccupiedPaperReadList (actualSmoothRoot s.L i.1)
    (canonicalRoute (actualFreeEndLift s.L s.positive j d true))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift s.L s.positive j d true)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldHistoryFreeHoleEndBank432
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let route:=canonicalRoute (actualFreeEndLift s.L s.positive i d false)
    if actualOccupiedPaperRouteEnd i.1 route=actualSmoothRoot s.L j.1 then
      (actualFreeEndFourier (actualOldHistoryCellEh432 hs s) d
        (actualFineCellIndex s.L s.positive i) j.2*actualOccupiedPaperAP cut i.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn i.1 route)
    else 0
  lift i j d:=actualFreeEndLift s.L s.positive i d false
  reads i j d:=(actualOccupiedPaperReadList i.1
    (canonicalRoute (actualFreeEndLift s.L s.positive i d false))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift s.L s.positive i d false)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

end Step17Source.Occupied.Marked
