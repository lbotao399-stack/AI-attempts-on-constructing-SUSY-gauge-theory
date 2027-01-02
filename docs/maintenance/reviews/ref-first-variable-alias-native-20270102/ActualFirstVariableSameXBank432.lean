import ActualOccupiedSharpOpenPathBank432
import ActualFirstVariableBox432

/-! Source candidate for the missing literal first VARIABLE-m primitive alias.
The original fixed physical path formulas are retained with the genuine m
box digits and one soft width-L spin history; the retained width-one fine
projection is unchanged. This proposed module has not been elaborated. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.OriginalOccupiedBandBilinearPole851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

def actualFirstVariableRoute (L m:ℕ)(p:ActualFirstVariablePathChoice L m):List Step:=
  actualOccupiedOrderedRoute (actualFirstVariableOffset L m p.1) p.2

def actualFirstVariableBandNonprincipal (W:ℕ)(hW:0<W)(m:ℕ)(p:HistMomentum):Fin 4→ℂ:=
  fun i=>∑r∈Finset.univ.erase (histPrincipalAlias W hW),
    let q:=histAliasMomentum W p r
    histBox W q^(2*m)*Complex.sin (q i)/((W:ℂ)*(actualBandOmega q+actualBandK q))

def actualFirstVariableBandA (W m:ℕ)(p:HistMomentum):ℂ:=
  histBox W (histScale W p)^(2*m)

def actualFirstVariableBandSymbol (W:ℕ)(hW:0<W)(m:ℕ)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  let A:=actualFirstVariableBandA W m p
  let v:=actualFirstVariableBandNonprincipal W hW m p
  let den:=denominator (actualBandD W p) A (actualBandW W p) v (actualBandd W p)
  let num:=numerator (actualBandD W p) A v (actualBandd W p)
  let f:=actualBandD W p/den
  let u:=fun i=>num i/den
  Paper.gammaFive * ((2*f-1) • (1:Matrix (Fin 4) (Fin 4) ℂ)+
    (2*Complex.I) • ∑ i,u i • Paper.gamma i)

def actualFirstVariableBandProjection (W:ℕ)(hW:0<W)(m:ℕ)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  (1/2:ℂ) • (1+actualFirstVariableBandSymbol W hW m p)

def actualFirstVariableBandFourier (W:ℕ)(hW:0<W)(m:ℕ)(d:LiftVector)(i j:Fin 4):ℂ:=
  actualFreeEndFourier (actualFirstVariableBandSymbol W hW m) d i j


def actualFirstVariableSmoothColorColumnBank (L m:ℕ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _:=ActualFirstVariablePathChoice L m
  coeff x y p:=
    let route:=actualFirstVariableRoute L m p
    if actualOccupiedPaperRouteEnd x.1 route=actualSmoothRoot L y.1 ∧ x.2=y.2 then
      (actualFirstVariableColumnScalar L m*actualOccupiedPaperAP cut x.1 route) •
        Paper.adjoint (actualOccupiedPaperTransport Vf x.1 route)
    else 0
  lift _ _ p:=fun i=>(stride:ℤ)*actualFirstVariableOffset L m p.1 i
  reads x _ p:=(actualOccupiedPaperReadList x.1 (actualFirstVariableRoute L m p)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualFirstVariableRoute L m p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualFirstVariableBandBlockCoeff (W:ℕ)(hW:0<W)(m:ℕ)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(x y:SpinSite N)
    (p:ActualOccupiedFourierPath):ActualColorBlock:=
  let route:=actualOccupiedOrderedRoute p.1 p.2
  if actualOccupiedPaperRouteEnd x.1 route=y.1 then
    (actualFirstVariableBandFourier W hW m p.1 x.2 y.2/24*
      actualOccupiedPaperAP cut x.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport U x.1 route)
  else 0

def actualFirstVariableBandBlockErrorCoeff (W:ℕ)(hW:0<W)(m:ℕ)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):ActualColorBlock:=
  if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p.1)=y.1 then
    (actualFirstVariableBandFourier W hW m p.1.1.1 x.2 p.2*
      actualFirstVariableBandFourier W hW m p.1.2.1 p.2 y.2/(24:ℂ)^2*
      actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p.1)) •
      actualBandCappedDifference U x.1 η K p.1
  else 0

/-- Physical read conversion is a literal list: for a first MID
stored link it is its two actual hard physical stored links.
No independent MID Haar integration is inserted by this bank. -/
def actualFirstVariableBandColorTransportBank (W:ℕ)(hW:0<W)(m:ℕ)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedFourierPath
  coeff:=actualFirstVariableBandBlockCoeff W hW m U cut
  lift _ _ p:=fun μ=>(stride:ℤ)*p.1 μ
  reads x _ p:=(actualOccupiedPaperReadList x.1 (actualOccupiedOrderedRoute p.1 p.2)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualFirstVariableBandColorErrorBank (W:ℕ)(hW:0<W)(m:ℕ)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=ActualOccupiedTwoBandPaths×Fin 4
  coeff:=actualFirstVariableBandBlockErrorCoeff W hW m U cut η K
  lift _ _ p:=fun μ=>(stride:ℤ)*actualBandTotalLift p.1 μ
  reads x _ p:=(actualBandGroupedReadList x.1 p.1).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*((actualBandJoinedRoute p.1).length+
      (actualBandComparisonRoute p.1).length))
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualFirstVariableBandColorProjectionBank (W:ℕ)(hW:0<W)(m:ℕ)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=actualFirstVariableBandColorTransportBank W hW m U cut readMap stride a
  let E:=actualFirstVariableBandColorErrorBank W hW m U cut η K readMap stride a
  ActualCountableColorPath.scale (1/2:ℂ) (ActualCountableColorPath.add
    ActualCountableColorPath.one
    (ActualCountableColorPath.mul A
       (ActualCountableColorPath.series actualBandBinomialCoefficient
          (ActualCountableColorPath.pow E))))

def actualFirstVariableCellSmoothColumn (L m:ℕ)(p:HistMomentum):
    Matrix (ActualCellSpin L) (Fin 4) ℂ:=
  fun a b=>if a.2=b then
    ((L:ℝ)*Real.sqrt L:ℝ)/(L:ℂ)^(4*m)*
    ∑d:ActualFirstVariableOffsetChoice L m,
      if ∀i:Fin 4,(L:ℤ) ∣ actualCellCentered L a.1 i+actualFirstVariableOffset L m d i
      then Complex.exp (Complex.I*∑i,p i*
        (((actualCellCentered L a.1 i+actualFirstVariableOffset L m d i)/(L:ℤ):ℤ):ℂ))
      else 0
    else 0

def actualFirstVariableCellAF (L m:ℕ)(p:HistMomentum):
    Matrix (ActualCellCompression L) (ActualCellSpin L) ℂ:=
  fun a b=>match a with
  | .inl f=>if f.val=b then 1 else 0
  | .inr g=>actualFirstVariableCellSmoothColumn L m (-p) b g.val

def actualFirstVariableCellAG (L m:ℕ)(p:HistMomentum):
    Matrix (ActualCellCompression L) (Fin 4) ℂ:=
  fun a b=>match a with
  | .inl f=>actualFirstVariableCellSmoothColumn L m p f.val b
  | .inr g=>if g.val=b then 1 else 0

/-- Original real positive two-space Gram, analytically continued
by transpose at -p (NOT conjugate transpose at complex p).
The flat curvature graph is zero. -/
def actualFirstVariableCellGram (L m:ℕ)(hL:0<L)
    (p:HistMomentum):Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  let AF:=actualFirstVariableCellAF L m p
  let AG:=actualFirstVariableCellAG L m p
  let P:=actualCellFineBand 1 L (by decide) .smooth p
  let H:=actualFirstVariableBandProjection L hL m p
  AF*P*(actualFirstVariableCellAF L m (-p))ᵀ + AG*(1-H)*(actualFirstVariableCellAG L m (-p))ᵀ

def actualFirstVariableCellResolvent (L m:ℕ)(hL:0<L)(ζ:ℂ)(p:HistMomentum):
    Matrix (ActualCellCompression L) (ActualCellCompression L) ℂ:=
  (actualFirstVariableCellGram L m hL p - ζ • 1)⁻¹

def actualFirstVariableCellKrow (L m:ℕ)(hL:0<L)(p:HistMomentum):
    Matrix (ActualCellSpin L) (ActualCellCompression L) ℂ:=
  actualCellFineBand 1 L (by decide) .smooth p*(actualFirstVariableCellAF L m (-p))ᵀ*
    actualFirstVariableCellResolvent L m hL 0 p

def actualFirstVariableCellTrow (L m:ℕ)(hL:0<L)(p:HistMomentum):
    Matrix (Fin 4) (ActualCellCompression L) ℂ:=
  (1-actualFirstVariableBandProjection L hL m p)*(actualFirstVariableCellAG L m (-p))ᵀ*
    actualFirstVariableCellResolvent L m hL 0 p

def actualFirstVariableCellParticleEnd (L m:ℕ)(hL:0<L)(p:HistMomentum):
    Matrix (Fin 4) (ActualCellSpin L) ℂ:=
  actualFirstVariableCellTrow L m hL p*actualFirstVariableCellAF L m p

def actualFirstVariableCellHoleEnd (L m:ℕ)(hL:0<L)(p:HistMomentum):
    Matrix (ActualCellSpin L) (Fin 4) ℂ:=
  actualFirstVariableCellKrow L m hL p*actualFirstVariableCellAG L m p*
    actualFirstVariableBandProjection L hL m p


def actualFirstVariableCompressionCorrectorBank (L m:ℕ)(hL:0<L)
    (ζ:ℂ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read where
  Path _ _:=LiftVector
  coeff i j z:=
    let route:=canonicalRoute (actualSpinCompressionLift L hL i j z)
    if actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite L i) route=
        actualSpinCompressionFineSite L j then
      (actualFreeEndFourier (actualFirstVariableCellResolvent L m hL ζ) z
        (actualSpinCompressionCellIndex L hL i) (actualSpinCompressionCellIndex L hL j)*
        actualOccupiedPaperAP cut (actualSpinCompressionFineSite L i) route) •
      Paper.adjoint (actualOccupiedPaperTransport Vf
        (actualSpinCompressionFineSite L i) route)
    else 0
  lift:=actualSpinCompressionLift L hL
  reads i j z:=(actualOccupiedPaperReadList (actualSpinCompressionFineSite L i)
    (canonicalRoute (actualSpinCompressionLift L hL i j z))).flatMap readMap
  weight i j z:=Real.exp (a*(canonicalRoute (actualSpinCompressionLift L hL i j z)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualFirstVariableFreeParticleEndBank (L m:ℕ)(hL:0<L)
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite N) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let x:=actualSmoothRoot L i.1
    let route:=canonicalRoute (actualFreeEndLift L hL j d true)
    if actualOccupiedPaperRouteEnd x route=j.1 then
      (actualFreeEndFourier (actualFirstVariableCellParticleEnd L m hL) d i.2
        (actualFineCellIndex L hL j)*actualOccupiedPaperAP cut x route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn x route)
    else 0
  lift i j d:=actualFreeEndLift L hL j d true
  reads i j d:=(actualOccupiedPaperReadList (actualSmoothRoot L i.1)
    (canonicalRoute (actualFreeEndLift L hL j d true))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift L hL j d true)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualFirstVariableFreeHoleEndBank (L m:ℕ)(hL:0<L)
    (Vcolumn:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite M) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let route:=canonicalRoute (actualFreeEndLift L hL i d false)
    if actualOccupiedPaperRouteEnd i.1 route=actualSmoothRoot L j.1 then
      (actualFreeEndFourier (actualFirstVariableCellHoleEnd L m hL) d
        (actualFineCellIndex L hL i) j.2*actualOccupiedPaperAP cut i.1 route) •
      Paper.adjoint (actualOccupiedPaperTransport Vcolumn i.1 route)
    else 0
  lift i j d:=actualFreeEndLift L hL i d false
  reads i j d:=(actualOccupiedPaperReadList i.1
    (canonicalRoute (actualFreeEndLift L hL i d false))).flatMap readF
  weight i j d:=Real.exp (a*(canonicalRoute (actualFreeEndLift L hL i d false)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualFirstVariableS (L m:ℕ)(X:Paper.GaugeField N)(cutF:Paper.Lattice N)(a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read):ActualCountableColorPath (SpinSite N) (SpinSite M) Read:=
  actualFirstVariableSmoothColorColumnBank L m X cutF readX 1 a

def actualFirstVariableH (L m:ℕ)(hL:0<L)(Us:Paper.GaugeField M)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readC:(Paper.Lattice M×Fin 4)→List Read):ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstVariableBandColorProjectionBank L hL m Us cutC η K readC L a

section FirstVariablePhysical
variable (L m:ℕ)(hL:0<L)
variable (X:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)

def actualFirstVariablePairProduct (z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw:=actualCompressionProductBank
    (actualFirstVariableS L m X cutF a readX)
    (actualFirstColorP X cutF a readX) ActualCountableColorPath.one
    (actualFirstVariableH L m hL Ustar cutC η K a readC) z ζ
    (actualFirstVariableCompressionCorrectorBank L m hL ζ X cutF readX a)
  flat:=actualCompressionProductBank
    (actualFirstVariableS L m (fun _=>1) cutF a readX)
    (actualFirstColorP (fun _=>1) cutF a readX) ActualCountableColorPath.one
    (actualFirstVariableH L m hL (fun _=>1) cutC η K a readC) 0 ζ
    (actualFirstVariableCompressionCorrectorBank L m hL ζ (fun _=>1) cutF readX a)
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
def actualFirstVariableResidual (z ζ:ℂ):=
  actualCompressionGroupedResidual
    (actualFirstVariablePairProduct L m hL X Ustar cutF cutC η K a readX readC z ζ)
    L X readX a
def actualFirstVariableResolvent (z ζ:ℂ):=
  actualCompressionCountableInverse
    (actualFirstVariableCompressionCorrectorBank L m hL ζ X cutF readX a)
    (actualFirstVariableResidual L m hL X Ustar cutF cutC η K a readX readC z ζ)
def actualFirstVariableKT (z:ℂ):=
  actualColorKT
    (actualFirstVariableS L m X cutF a readX)
    (actualFirstColorP X cutF a readX) ActualCountableColorPath.one
    (actualFirstVariableH L m hL Ustar cutC η K a readC)
    (actualFirstVariableResolvent L m hL X Ustar cutF cutC η K a readX readC z 0) z
def actualFirstVariableGraph
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  let H:=actualFirstVariableH L m hL Ustar cutC η K a readC
  let H0:=actualFirstVariableH L m hL (fun _=>1) cutC η K a readC
  let raw:=actualColorOutputGraph (actualFirstVariableS L m X cutF a readX) H
    (actualColorStationaryC Gout H)
    (actualFirstVariableKT L m hL X Ustar cutF cutC η K a readX readC z) z
  let flat:=actualColorOutputGraph (actualFirstVariableS L m (fun _=>1) cutF a readX) H0
    (actualColorStationaryC (Gout.scale 0) H0)
    (actualFirstVariableKT L m hL (fun _=>1) (fun _=>1) cutF cutC η K a readX readC 0) 0
  actualColorGroupedOutputGraph raw flat (fun _ _=>Equiv.refl _) L Ustar readC a
def actualFirstVariableContour (z:ℂ):ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualFirstVariableResolvent L m hL X Ustar cutF cutC η K a readX readC z ζ
  sameShape _ _ _:=Equiv.refl _
def actualFirstVariableWickRaw (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives
    (actualFirstVariableS L m X cutF a readX) ActualCountableColorPath.one
    (actualFirstColorP X cutF a readX)
    (actualFirstVariableH L m hL Ustar cutC η K a readC)
    (actualFirstVariableKT L m hL X Ustar cutF cutC η K a readX readC z) z
end FirstVariablePhysical
section FirstVariableSharp
variable (L m:ℕ)(hL:0<L)(X Vstar:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
def actualFirstVariableSharpWickDistinctP1 (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualFirstVariableWickRaw L m hL X Ustar cutF cutC η K a readX readC z
  let flat:=actualFirstVariableWickRaw L m hL (fun _=>1) (fun _=>1)
    cutF cutC η K a readX readC 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep (fun _ _=>Equiv.refl _)
    (fun i=>actualSmoothRoot L i.1) X readX a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh (fun _ _=>Equiv.refl _)
    Prod.fst X readX a
  let P1:=actualFirstColorP Vstar cutF a readVs
  {raw with P:=P1, Pc:=ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep:=(actualFirstVariableFreeParticleEndBank L m hL X cutF readX a).add ep,
    Eh:=(actualFirstVariableFreeHoleEndBank L m hL X cutF readX a).add eh}
end FirstVariableSharp

end Step17Source.Occupied.Marked
