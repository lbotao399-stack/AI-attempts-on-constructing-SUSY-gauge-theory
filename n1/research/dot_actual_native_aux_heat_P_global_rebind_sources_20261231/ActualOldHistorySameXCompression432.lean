import ActualOldHistoryPhysicalCell432
import ActualOccupiedOrdinaryPhysicalNeumann432
import ActualOccupiedCountablePhysicalEnds432

/-! Actual OLD ordinary nonempty cumulative spin history same-X
compression, explicit new physical client. Original prior stationary
Gin already evaluated on true X in its existing earlier cut; Gout on
true output Ustar. One actual current variable-m S, true P0(X), H(Ustar),
same flat pair and one KT; P1(Vstar) separately for final Wick.
No independent old-vs-new numeric fit, no bare history interacting
projection assertion. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X Vs:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)

def actualOldHistoryCurrentS432:ActualCountableColorPath (SpinSite N) (SpinSite M) Read:=
  actualFirstVariableSmoothColorColumnBank s.L s.m X cutF readX 1 a
def actualOldHistoryCurrentP0432:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldHistoryBandProjectionBank432 hs X cutF η K readX 1 a
def actualOldHistoryCurrentP1432:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualOldHistoryBandProjectionBank432 hs Vs cutF η K readVs 1 a
def actualOldHistoryCurrentH432:ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualOldHistoryBandProjectionBank432 (hs++[s]) Ustar cutC η K readC s.L a
def actualOldHistoryCurrentB432:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  ActualCountableColorPath.one.add
    (actualColorStationaryC Gin (actualOldHistoryCurrentP0432 hs X cutF η K a readX))

/-- Literal same paired raw/flat actual original expression.
Both P0 and S use SAME X. Physical earlier Gin includes all
prior stationary labels even though flat coefficients zero. -/
def actualOldHistoryPairedCompression432(z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw:=actualCompressionProductBank
    (actualOldHistoryCurrentS432 s X cutF a readX)
    (actualOldHistoryCurrentP0432 hs X cutF η K a readX)
    (actualOldHistoryCurrentB432 hs X cutF η K a readX Gin)
    (actualOldHistoryCurrentH432 hs s Ustar cutC η K a readC) z ζ
    (actualOldHistoryCellCorrectorBank432 hs s ζ X cutF readX a)
  flat:=actualCompressionProductBank
    (actualOldHistoryCurrentS432 s (fun _=>1) cutF a readX)
    (actualOldHistoryCurrentP0432 hs (fun _=>1) cutF η K a readX)
    (actualOldHistoryCurrentB432 hs (fun _=>1) cutF η K a readX (Gin.scale 0))
    (actualOldHistoryCurrentH432 hs s (fun _=>1) cutC η K a readC) 0 ζ
    (actualOldHistoryCellCorrectorBank432 hs s ζ (fun _=>1) cutF readX a)
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl

def actualOldHistoryCompressionResidual432(z ζ:ℂ):=
  actualCompressionGroupedResidual
    (actualOldHistoryPairedCompression432 hs s X Ustar cutF cutC η K a readX readC Gin z ζ)
    s.L X readX a

def actualOldHistoryCompressionResolvent432(z ζ:ℂ):=
  actualCompressionCountableInverse
    (actualOldHistoryCellCorrectorBank432 hs s ζ X cutF readX a)
    (actualOldHistoryCompressionResidual432 hs s X Ustar cutF cutC η K a readX readC Gin z ζ)

def actualOldHistoryCurrentKT432(z:ℂ):=
  actualColorKT (actualOldHistoryCurrentS432 s X cutF a readX)
    (actualOldHistoryCurrentP0432 hs X cutF η K a readX)
    (actualOldHistoryCurrentB432 hs X cutF η K a readX Gin)
    (actualOldHistoryCurrentH432 hs s Ustar cutC η K a readC)
    (actualOldHistoryCompressionResolvent432 hs s X Ustar cutF cutC η K a readX readC Gin z 0) z

def actualOldHistoryCurrentWickRaw432(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives
    (actualOldHistoryCurrentS432 s X cutF a readX)
    (actualOldHistoryCurrentB432 hs X cutF η K a readX Gin)
    (actualOldHistoryCurrentP0432 hs X cutF η K a readX)
    (actualOldHistoryCurrentH432 hs s Ustar cutC η K a readC)
    (actualOldHistoryCurrentKT432 hs s X Ustar cutF cutC η K a readX readC Gin z) z

/-- Direct exact free ends added once to the whole grouped raw-flat
difference of actual same-expression paths. P1(Vs) genuinely separate,
internal M0 still on same X. No replacement of numerical source. -/
def actualOldHistoryCurrentSharpWick432(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualOldHistoryCurrentWickRaw432 hs s X Ustar cutF cutC η K a readX readC Gin z
  let flat:=actualOldHistoryCurrentWickRaw432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a readX readC (Gin.scale 0) 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep (fun _ _=>Equiv.refl _)
    (fun i=>actualSmoothRoot s.L i.1) X readX a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh (fun _ _=>Equiv.refl _)
    Prod.fst X readX a
  let P1:=actualOldHistoryCurrentP1432 hs Vs cutF η K a readVs
  {raw with P:=P1,Pc:=ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep:=(actualOldHistoryFreeParticleEndBank432 hs s X cutF readX a).add ep,
    Eh:=(actualOldHistoryFreeHoleEndBank432 hs s X cutF readX a).add eh}

def actualOldHistoryCurrentGraph432
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  let H:=actualOldHistoryCurrentH432 hs s Ustar cutC η K a readC
  let H0:=actualOldHistoryCurrentH432 hs s (fun _=>1) cutC η K a readC
  let raw:=actualColorOutputGraph (actualOldHistoryCurrentS432 s X cutF a readX) H
    (actualColorStationaryC Gout H)
    (actualOldHistoryCurrentKT432 hs s X Ustar cutF cutC η K a readX readC Gin z) z
  let flat:=actualColorOutputGraph (actualOldHistoryCurrentS432 s (fun _=>1) cutF a readX) H0
    (actualColorStationaryC (Gout.scale 0) H0)
    (actualOldHistoryCurrentKT432 hs s (fun _=>1) (fun _=>1) cutF cutC η K a readX readC (Gin.scale 0) 0) 0
  actualColorGroupedOutputGraph raw flat (fun _ _=>Equiv.refl _) s.L Ustar readC a

def actualOldHistoryCurrentContour432(z:ℂ):ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualOldHistoryCompressionResolvent432 hs s X Ustar cutF cutC η K a readX readC Gin z ζ
  sameShape _ _ _:=Equiv.refl _

end Step17Source.Occupied.Marked
