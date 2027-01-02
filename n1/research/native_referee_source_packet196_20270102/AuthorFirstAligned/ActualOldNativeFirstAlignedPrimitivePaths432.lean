import ActualOldNativeFirstPathShapes432
import ActualOldNativeHeldPairCore432
/-! Construct every first chronological native primitive on the same
literal single-grid corrected held pair. P0 uses independent aligned-F reads; the column uses X
from the RAW field clip, P1 reads independent repaired Vstar, H reads
repaired Ustar. Incoming stationary graph is literally identity B.
Original grouped residual is formed from raw Gram×corrector and the
literal FLAT expression at zero wave, sharing exact primitive shape.
No arbitrary new inverse, source matrix, or fitted Wick callback. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
variable (L:ℕ)(hL:0<L)(hn:n=L*m)
variable (p:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)

def actualOldNativeFirstAlignedS432:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read:=
  actualOldNativeSmoothColorColumn432 L hL hn p.Vcolumn cutF readX a
def actualOldNativeFirstAlignedP0432:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  actualOldNativeBareInitialCutColorProjectionBank432 cutF p.Vf readF 1 a
def actualOldNativeFirstAlignedP1432:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  actualOldNativeBareInitialCutColorProjectionBank432 cutF p.Vstar readVs 1 a
def actualOldNativeFirstAlignedH432:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read:=
  actualOldNativeFirstSmoothBandProjection432 L hL p.Ustar cutC η K readC a

def actualOldNativeCompressionRawFlatFromShape432 {I R:Type}
    {A B:ActualCountableColorPath I I R}(h:ActualOldNativeFixedCountableShape432 A B):
    ActualOldNativeCompressionRawFlatPaths432 I R:=
  ⟨A,B,h.shape,h.sameLift⟩

/-- Exact original shape paired raw and flat full product. The flat
field is identity on both native physical grids, NOT independent
fitted coefficient. The true same-lift is definitional on exact
countable constructors (the flat coefficient may differ). -/
def actualOldNativeFirstAlignedPairedProduct432(z ζ:ℂ):
    ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read:=by
  let h:=actualOldNativeCompressionProductShape432
    (actualOldNativeSmoothColumnShape432 L hL hn p.Vcolumn (fun _=>1) cutF readX a)
    (actualOldNativeBareProjectionShape432 cutF p.Vf (fun _=>1) readF 1 a)
    (ActualOldNativeFixedCountableShape432.refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))
    (actualOldNativeBandProjectionShape432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
      (actualOldNativeOccupiedSpinFourier432 L hL .smooth) p.Ustar (fun _=>1) cutC η K readC L a)
    (actualOldNativeCorrectorShape432 1 L (by decide) hL hn ζ ζ p.Vcolumn (fun _=>1) cutF readX a)
    z 0 ζ ζ
  exact actualOldNativeCompressionRawFlatFromShape432 h

def actualOldNativeFirstAlignedResidual432(z ζ:ℂ):ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeCompressionGroupedResidual432
    (actualOldNativeFirstAlignedPairedProduct432 L hL hn p cutF cutC η K a readX readF readC z ζ)
    L hL hn p.Vcolumn readX a

def actualOldNativeFirstAlignedResolvent432(z ζ:ℂ):ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeCompressionCountableInverse432
    (actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ p.Vcolumn cutF readX a)
    (actualOldNativeFirstAlignedResidual432 L hL hn p cutF cutC η K a readX readF readC z ζ)

def actualOldNativeFirstAlignedKT432(z:ℂ):ActualCountableColorPath ((ActualOldNativeSpinSite432 n)⊕(ActualOldNativeSpinSite432 m)) (ActualOldNativeSpinCompression432 n m) Read:=
  actualOldNativeColorKT432
    (actualOldNativeFirstAlignedS432 L hL hn p cutF a readX)
    (actualOldNativeFirstAlignedP0432 p cutF a readF)
    ActualCountableColorPath.one
    (actualOldNativeFirstAlignedH432 L hL p cutC η K a readC)
    (actualOldNativeFirstAlignedResolvent432 L hL hn p cutF cutC η K a readX readF readC z 0) z

/-- Actual first nine ordinary old physical primitive paths, separated
P0/P1 and literal corrected FT/KT expression. The original *sharp
open ends grouped free subtraction* is a further exact adapter, not
claimed here. Current particle/hole bank is original factorized
literal source, with exact term labels; its absolute rate is not
the final sharp CL^-3/2 physical estimate. -/
def actualOldNativeFirstAlignedPrimitivePaths432(z:ℂ):ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  actualOldNativeBuildDistinctP1Wick432
    (actualOldNativeFirstAlignedS432 L hL hn p cutF a readX)
    ActualCountableColorPath.one
    (actualOldNativeFirstAlignedP0432 p cutF a readF)
    (actualOldNativeFirstAlignedP1432 p cutF a readVs)
    (actualOldNativeFirstAlignedH432 L hL p cutC η K a readC)
    (actualOldNativeFirstAlignedKT432 L hL hn p cutF cutC η K a readX readF readC z) z

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedPairedProduct432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedKT432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedPrimitivePaths432
