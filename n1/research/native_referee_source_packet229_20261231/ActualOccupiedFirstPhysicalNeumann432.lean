import ActualOccupiedOrdinaryPhysicalNeumann432
import ActualOccupiedBareTranslatedCut432

/-! Actual first hard-two compound source: the measured bare
projection is the grouped Wilson sign on the compatible MID links
derived from raw hard-two U. The auxiliary smooth column uses
separate clipped raw MID argument. Input stationary graph is
actually zero. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
variable (L:ℕ)(hL:0<L)
variable (Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)

def actualFirstColorS:ActualCountableColorPath (SpinSite N) (SpinSite M) Read:=
  actualSmoothColorColumnBank L Vcolumn cutF readColumn 1 a
def actualFirstColorP:ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualBareInitialCutColorProjectionBank cutF Vf readF 1 a
def actualFirstColorH:ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualBandColorProjectionBank L hL .smooth Ustar cutC η K readC L a

def actualFirstCompressionPairedProduct (z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw := actualCompressionProductBank
    (actualFirstColorS L Vcolumn cutF a readColumn)
    (actualFirstColorP Vf cutF a readF)
    ActualCountableColorPath.one
    (actualFirstColorH L hL Ustar cutC η K a readC)
    z ζ (actualSpinCompressionCorrectorBank 1 L (by decide) hL ζ Vcolumn cutF readColumn a)
  flat := actualCompressionProductBank
    (actualFirstColorS L (fun _=>1) cutF a readColumn)
    (actualFirstColorP (fun _=>1) cutF a readF)
    ActualCountableColorPath.one
    (actualFirstColorH L hL (fun _=>1) cutC η K a readC)
    0 ζ (actualSpinCompressionCorrectorBank 1 L (by decide) hL ζ (fun _=>1) cutF readColumn a)
  shape i j:=Equiv.refl _
  sameLift i j p:=rfl

def actualFirstCompressionResidualBank (z ζ:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  actualCompressionGroupedResidual
    (actualFirstCompressionPairedProduct L hL Vf Vcolumn Ustar cutF cutC η K a
      readF readColumn readC z ζ) L Vcolumn readColumn a

def actualFirstCompressionResolventBank (z ζ:ℂ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  actualCompressionCountableInverse
    (actualSpinCompressionCorrectorBank 1 L (by decide) hL ζ Vcolumn cutF readColumn a)
    (actualFirstCompressionResidualBank L hL Vf Vcolumn Ustar cutF cutC η K a
      readF readColumn readC z ζ)

def actualFirstCompressionKTBank (z:ℂ):
    ActualCountableColorPath (SpinSite N⊕SpinSite M) (SpinCompression N M) Read:=
  actualColorKT (actualFirstColorS L Vcolumn cutF a readColumn)
    (actualFirstColorP Vf cutF a readF) ActualCountableColorPath.one
    (actualFirstColorH L hL Ustar cutC η K a readC)
    (actualFirstCompressionResolventBank L hL Vf Vcolumn Ustar cutF cutC
       η K a readF readColumn readC z 0) z

end Step17Source.Occupied.Marked
