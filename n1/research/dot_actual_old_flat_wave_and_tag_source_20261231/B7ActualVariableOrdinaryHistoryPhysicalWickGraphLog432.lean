import B7ActualVariableOrdinaryHistoryFreeBandsCompressionEnds432
import B7ActualOrdinaryCorrectedHeldWickFixedKind432

/-! Actual ordinary smooth auxiliary physical primitive bank.
The same expression tree is evaluated on the physical compatible
pair and on flat zero-wave reference. The previous actual stationary
curvature-row bank is retained with zero coefficients at flat rather
than deleting labels. Thus paired residual shape is reflexive.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

variable (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
variable (Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)

def actualHistoryOrdinaryColorS:ActualCountableColorPath (SpinSite N) (SpinSite M) Read:=
  actualFirstVariableSmoothColorColumnBank step.L (step.J-1) Vcolumn cutF readColumn 1 a
def actualHistoryOrdinaryColorP:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualHistoryBandColorProjectionBank tail Vf cutF η K readF 1 a
def actualHistoryOrdinaryColorH:ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualHistoryBandColorProjectionBank (step::tail) Ustar cutC η K readC step.L a
def actualHistoryOrdinaryColorB:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  ActualCountableColorPath.one.add (actualColorStationaryC Gin
    (actualHistoryOrdinaryColorP tail Vf cutF η K a readF))

/-- Same actual shape, raw and flat (zero-wave) product. Every raw
path keeps its actual primitive branch and numeric coefficient; flat
evaluates the same branch with identity transport and zero graph. -/
def actualHistoryOrdinaryCompressionPairedProduct (z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw := actualCompressionProductBank
    (actualHistoryOrdinaryColorS step Vcolumn cutF a readColumn)
    (actualHistoryOrdinaryColorP tail Vf cutF η K a readF)
    (actualHistoryOrdinaryColorB tail Vf cutF η K a readF Gin)
    (actualHistoryOrdinaryColorH step tail Ustar cutC η K a readC)
    z ζ (actualHistoryCompressionCorrectorBank step tail ζ Vcolumn cutF readColumn a)
  flat := actualCompressionProductBank
    (actualHistoryOrdinaryColorS step (fun _=>1) cutF a readColumn)
    (actualHistoryOrdinaryColorP tail (fun _=>1) cutF η K a readF)
    (actualHistoryOrdinaryColorB tail (fun _=>1) cutF η K a readF (Gin.scale 0))
    (actualHistoryOrdinaryColorH step tail (fun _=>1) cutC η K a readC)
    0 ζ (actualHistoryCompressionCorrectorBank step tail ζ (fun _=>1) cutF readColumn a)
  shape i j:=Equiv.refl _
  sameLift i j p:=rfl

def actualHistoryOrdinaryCompressionResidualBank (z ζ:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  actualCompressionGroupedResidual
    (actualHistoryOrdinaryCompressionPairedProduct step tail Vf Vcolumn Ustar cutF cutC η K a
      readF readColumn readC Gin z ζ) step.L Vcolumn readColumn a

/-- Actual corrected resolvent expression with all primitive
countably lifted labels. Exact signed value follows by the original
absolute row bound and complete flat convolution, not at a finite
primitive truncation. -/
def actualHistoryOrdinaryCompressionResolventBank (z ζ:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  actualCompressionCountableInverse
    (actualHistoryCompressionCorrectorBank step tail ζ Vcolumn cutF readColumn a)
    (actualHistoryOrdinaryCompressionResidualBank step tail Vf Vcolumn Ustar cutF cutC η K a
      readF readColumn readC Gin z ζ)

/-- One common inverse at ζ=0 supplies internal and both open
rows. Actual local graph/closed trace paths are then obtained
from these same records, not a second compression. -/
def actualHistoryOrdinaryCompressionKTBank (z:ℂ):
    ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read:=
  actualColorKT (actualHistoryOrdinaryColorS step Vcolumn cutF a readColumn)
    (actualHistoryOrdinaryColorP tail Vf cutF η K a readF)
    (actualHistoryOrdinaryColorB tail Vf cutF η K a readF Gin)
    (actualHistoryOrdinaryColorH step tail Ustar cutC η K a readC)
    (actualHistoryOrdinaryCompressionResolventBank step tail Vf Vcolumn Ustar cutF cutC
       η K a readF readColumn readC Gin z 0) z

/-- Same actual W/X fields and actual stationary incoming graph on W.
Only the physical incoming P1 is independently rebuilt on Vstar. -/
def actualHistoryOrdinaryWickRaw (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read :=
  actualBuildPhysicalWickPrimitives
    (actualHistoryOrdinaryColorS step Vcolumn cutF a readColumn)
    (actualHistoryOrdinaryColorB tail Vf cutF η K a readF Gin)
    (actualHistoryOrdinaryColorP tail Vf cutF η K a readF)
    (actualHistoryOrdinaryColorH step tail Ustar cutC η K a readC)
    (actualHistoryOrdinaryCompressionKTBank step tail Vf Vcolumn Ustar cutF cutC
      η K a readF readColumn readC Gin z) z

def actualHistoryOrdinaryGraph
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ) :=
  let H := actualHistoryOrdinaryColorH step tail Ustar cutC η K a readC
  let H0 := actualHistoryOrdinaryColorH step tail (fun _=>1) cutC η K a readC
  let raw := actualColorOutputGraph
    (actualHistoryOrdinaryColorS step Vcolumn cutF a readColumn) H
    (actualColorStationaryC Gout H)
    (actualHistoryOrdinaryCompressionKTBank step tail Vf Vcolumn Ustar cutF cutC
      η K a readF readColumn readC Gin z) z
  let flat := actualColorOutputGraph
    (actualHistoryOrdinaryColorS step (fun _=>1) cutF a readColumn) H0
    (actualColorStationaryC (Gout.scale 0) H0)
    (actualHistoryOrdinaryCompressionKTBank step tail (fun _=>1) (fun _=>1)
      (fun _=>1) cutF cutC η K a readF readColumn readC (Gin.scale 0) 0) 0
  actualColorGroupedOutputGraph raw flat (fun _ _=>Equiv.refl _) step.L Ustar readC a

def actualHistoryOrdinaryContour (z:ℂ) :
    ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ := actualHistoryOrdinaryCompressionResolventBank step tail Vf Vcolumn Ustar
    cutF cutC η K a readF readColumn readC Gin z ζ
  sameShape _ _ _ := Equiv.refl _

variable (Vstar:Paper.GaugeField N)(readVs:(Paper.Lattice N×Fin 4)→List Read)

def actualHistoryOrdinaryWickSharpDistinctP1 (z:ℂ):
    ActualPhysicalWickPrimitiveBank N M Read :=
  let raw := actualHistoryOrdinaryWickRaw step tail Vf Vcolumn Ustar cutF cutC
    η K a readF readColumn readC Gin z
  let flat := actualHistoryOrdinaryWickRaw step tail (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a readF readColumn readC (Gin.scale 0) 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep (fun _ _=>Equiv.refl _)
    (fun i=>actualSmoothRoot step.L i.1) Vcolumn readColumn a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh (fun _ _=>Equiv.refl _)
    Prod.fst Vcolumn readColumn a
  let P1 := actualHistoryOrdinaryColorP tail Vstar cutF η K a readVs
  {raw with
    P := P1, Pc := ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep := (actualHistoryFreeParticleEndBank step tail Vcolumn cutF readColumn a).add ep,
    Eh := (actualHistoryFreeHoleEndBank step tail Vcolumn cutF readColumn a).add eh}

end Step17Source.Occupied.Marked.VariableHistory
