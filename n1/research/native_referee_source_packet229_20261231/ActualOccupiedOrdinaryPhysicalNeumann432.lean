import ActualOccupiedCountableCorrectedCompression432

/-! Actual ordinary smooth auxiliary physical primitive bank.
The same expression tree is evaluated on the physical compatible
pair and on flat zero-wave reference. The previous actual stationary
curvature-row bank is retained with zero coefficients at flat rather
than deleting labels. Thus paired residual shape is reflexive.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

variable (W L:ℕ)(hW:0<W)(hL:0<L)
variable (Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)

def actualOrdinaryColorS:ActualCountableColorPath (SpinSite N) (SpinSite M) Read:=
  actualSmoothColorColumnBank L Vcolumn cutF readColumn 1 a
def actualOrdinaryColorP:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualBandColorProjectionBank W hW .smooth Vf cutF η K readF 1 a
def actualOrdinaryColorH:ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualBandColorProjectionBank (L*W) (Nat.mul_pos hL hW) .smooth Ustar cutC η K readC L a
def actualOrdinaryColorB:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  ActualCountableColorPath.one.add (actualColorStationaryC Gin
    (actualOrdinaryColorP W hW Vf cutF η K a readF))

/-- Same actual shape, raw and flat (zero-wave) product. Every raw
path keeps its actual primitive branch and numeric coefficient; flat
evaluates the same branch with identity transport and zero graph. -/
def actualOrdinaryCompressionPairedProduct (z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw := actualCompressionProductBank
    (actualOrdinaryColorS L Vcolumn cutF a readColumn)
    (actualOrdinaryColorP W hW Vf cutF η K a readF)
    (actualOrdinaryColorB W hW Vf cutF η K a readF Gin)
    (actualOrdinaryColorH W L hW hL Ustar cutC η K a readC)
    z ζ (actualSpinCompressionCorrectorBank W L hW hL ζ Vcolumn cutF readColumn a)
  flat := actualCompressionProductBank
    (actualOrdinaryColorS L (fun _=>1) cutF a readColumn)
    (actualOrdinaryColorP W hW (fun _=>1) cutF η K a readF)
    (actualOrdinaryColorB W hW (fun _=>1) cutF η K a readF (Gin.scale 0))
    (actualOrdinaryColorH W L hW hL (fun _=>1) cutC η K a readC)
    0 ζ (actualSpinCompressionCorrectorBank W L hW hL ζ (fun _=>1) cutF readColumn a)
  shape i j:=Equiv.refl _
  sameLift i j p:=rfl

def actualOrdinaryCompressionResidualBank (z ζ:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  actualCompressionGroupedResidual
    (actualOrdinaryCompressionPairedProduct W L hW hL Vf Vcolumn Ustar cutF cutC η K a
      readF readColumn readC Gin z ζ) L Vcolumn readColumn a

/-- Actual corrected resolvent expression with all primitive
countably lifted labels. Exact signed value follows by the original
absolute row bound and complete flat convolution, not at a finite
primitive truncation. -/
def actualOrdinaryCompressionResolventBank (z ζ:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  actualCompressionCountableInverse
    (actualSpinCompressionCorrectorBank W L hW hL ζ Vcolumn cutF readColumn a)
    (actualOrdinaryCompressionResidualBank W L hW hL Vf Vcolumn Ustar cutF cutC η K a
      readF readColumn readC Gin z ζ)

/-- One common inverse at ζ=0 supplies internal and both open
rows. Actual local graph/closed trace paths are then obtained
from these same records, not a second compression. -/
def actualOrdinaryCompressionKTBank (z:ℂ):
    ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read:=
  actualColorKT (actualOrdinaryColorS L Vcolumn cutF a readColumn)
    (actualOrdinaryColorP W hW Vf cutF η K a readF)
    (actualOrdinaryColorB W hW Vf cutF η K a readF Gin)
    (actualOrdinaryColorH W L hW hL Ustar cutC η K a readC)
    (actualOrdinaryCompressionResolventBank W L hW hL Vf Vcolumn Ustar cutF cutC
       η K a readF readColumn readC Gin z 0) z

end Step17Source.Occupied.Marked
