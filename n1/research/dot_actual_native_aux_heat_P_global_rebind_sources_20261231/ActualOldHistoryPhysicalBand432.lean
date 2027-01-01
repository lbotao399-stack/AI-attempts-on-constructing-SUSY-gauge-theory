import ActualOrdinaryCumulativeHistoryFilter432
import ActualFirstVariableSameXBank432

/-! Literal OLD cumulative smooth-band physical constructor from the
actual original centered filter history. This is a NEW named source
for previously unresolved actualSmoothHistory* imports; it is not
an assertion that those older candidate definitions were in scope.
Same bare Wilson k,omega and rationalized pole, theta=1/M and
complete original cumulative filter squared. Fixed-history
Fourier constants before physical covariantized path labels.
Analytic strip/caps and interacting projection branch separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.OriginalOccupiedBandBilinearPole851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N:ℕ+}{Read:Type}


def actualOldHistoryBandAliasVector432(hs:List ActualSmoothOccupiedStep)
    (q:HistMomentum)(i:Fin 4):ℂ:=
  (1/((actualSmoothHistoryWidth hs):ℂ))*(actualSmoothHistoryFilter hs q)^2*
    Complex.sin (q i)/(actualBandOmega q+actualBandK q)

def actualOldHistoryBandNonprincipal432(hs:List ActualSmoothOccupiedStep)
    (p:HistMomentum):Fin 4→ℂ:=fun i=>
  ∑r∈Finset.univ.erase (histPrincipalAlias ((actualSmoothHistoryWidth hs)) (actualSmoothHistoryWidth_pos hs)),
    actualOldHistoryBandAliasVector432 hs (histAliasMomentum ((actualSmoothHistoryWidth hs)) p r) i

def actualOldHistoryBandA432(hs:List ActualSmoothOccupiedStep)(p:HistMomentum):ℂ:=
  (((actualSmoothHistoryWidth hs)):ℂ)*(1/((actualSmoothHistoryWidth hs):ℂ))*
    (actualSmoothHistoryFilter hs (histScale ((actualSmoothHistoryWidth hs)) p))^2

def actualOldHistoryBandH432(hs:List ActualSmoothOccupiedStep)(p:HistMomentum):ℂ:=
  denominator (actualBandD ((actualSmoothHistoryWidth hs)) p) (actualOldHistoryBandA432 hs p) (actualBandW ((actualSmoothHistoryWidth hs)) p)
    (actualOldHistoryBandNonprincipal432 hs p) (actualBandd ((actualSmoothHistoryWidth hs)) p)

def actualOldHistoryBandNum432(hs:List ActualSmoothOccupiedStep)(p:HistMomentum):Fin 4→ℂ:=
  numerator (actualBandD ((actualSmoothHistoryWidth hs)) p) (actualOldHistoryBandA432 hs p)
    (actualOldHistoryBandNonprincipal432 hs p) (actualBandd ((actualSmoothHistoryWidth hs)) p)

def actualOldHistoryBandSymbol432(hs:List ActualSmoothOccupiedStep)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  let f:=actualBandD ((actualSmoothHistoryWidth hs)) p/actualOldHistoryBandH432 hs p
  let u:=fun i=>actualOldHistoryBandNum432 hs p i/actualOldHistoryBandH432 hs p
  Paper.gammaFive * ((2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+
    (2*Complex.I) • ∑i,u i • Paper.gamma i)

def actualOldHistoryBandProjection432(hs:List ActualSmoothOccupiedStep)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  (1/2:ℂ) • (1+actualOldHistoryBandSymbol432 hs p)

def actualOldHistoryBandFourier432(hs:List ActualSmoothOccupiedStep)
    (z:LiftVector)(a b:Fin 4):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualOldHistoryBandSymbol432 hs (fun i=>(p i:ℂ)) a b

/-- Exact single-step filter check; width and actual m retained.
No assumption that a multistep filter equals box(M)^m. -/
theorem actualOldHistoryBandFilterSingle432(s:ActualSmoothOccupiedStep)(q:HistMomentum):
    actualSmoothHistoryFilter [s] q=histBox s.L q^s.m:=by
  simp [actualSmoothHistoryFilter]

/-- Actual true one Fourier displacement and all24 physical
coordinate orders with fixed native endpoint condition.
AP sign is on chronological own stored cut exactly once. -/
def actualOldHistoryBandBlockCoeff432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(x y:SpinSite N)
    (p:ActualOccupiedFourierPath):ActualColorBlock:=
  let route:=actualOccupiedOrderedRoute p.1 p.2
  if actualOccupiedPaperRouteEnd x.1 route=y.1 then
    (actualOldHistoryBandFourier432 hs p.1 x.2 y.2/24*
      actualOccupiedPaperAP cut x.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport U x.1 route)
  else 0

/-- Actual complete paired endpoint-equal transport error;
one fixed intermediate spin, both true Fourier labels,
literal radial compact cap on full color difference. -/
def actualOldHistoryBandErrorCoeff432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):ActualColorBlock:=
  if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p.1)=y.1 then
    (actualOldHistoryBandFourier432 hs p.1.1.1 x.2 p.2*
      actualOldHistoryBandFourier432 hs p.1.2.1 p.2 y.2/(24:ℂ)^2*
      actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p.1)) •
      actualBandCappedDifference U x.1 η K p.1
  else 0

def actualOldHistoryBandTransportBank432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedFourierPath
  coeff:=actualOldHistoryBandBlockCoeff432 hs U cut
  lift _ _ p:=fun μ=>(stride:ℤ)*p.1 μ
  reads x _ p:=(actualOccupiedPaperReadList x.1 (actualOccupiedOrderedRoute p.1 p.2)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldHistoryBandErrorBank432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedTwoBandPaths×Fin 4
  coeff:=actualOldHistoryBandErrorCoeff432 hs U cut η K
  lift _ _ p:=fun μ=>(stride:ℤ)*actualBandTotalLift p.1 μ
  reads x _ p:=(actualBandGroupedReadList x.1 p.1).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*((actualBandJoinedRoute p.1).length+
      (actualBandComparisonRoute p.1).length))
  weight_nonneg _ _ _:=(Real.exp_pos _).le

/-- Literal original half-sign plus identity projection expansion.
This may be a totalized formal capped bank off the genuine cap;
do not infer offcap projection identity. History empty still
uses native Wilson interacting polarity separately at bare stage. -/
def actualOldHistoryBandProjectionBank432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistoryBandTransportBank432 hs U cut readMap stride a
  let E:=actualOldHistoryBandErrorBank432 hs U cut η K readMap stride a
  (ActualCountableColorPath.one.add
    (A.mul (ActualCountableColorPath.series actualBandBinomialCoefficient
      (ActualCountableColorPath.pow E)))).scale (1/2:ℂ)

end Step17Source.Occupied.Marked
