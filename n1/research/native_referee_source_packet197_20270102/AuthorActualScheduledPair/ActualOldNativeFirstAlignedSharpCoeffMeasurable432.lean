import ActualOldNativeFirstPhysicalSharpCoeffMeasurable432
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

/-! Exact fixed native chronological first-stage primitive shapes,
including full grouped raw-flat residual and common corrector series.
Each held draw evaluates the same actual formula at a different
corrected raw gauge; geometry/reads/weights remain identical; no
numerical coefficient equality asserted. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
open ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)

def actualOldNativeFirstSShape432:
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedS432 L hL hn p cutF a readX)
      (actualOldNativeFirstAlignedS432 L hL hn q cutF a readX):=
  actualOldNativeSmoothColumnShape432 L hL hn p.Vcolumn q.Vcolumn cutF readX a
def actualOldNativeFirstAlignedP0Shape432:
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedP0432 p cutF a readF)
      (actualOldNativeFirstAlignedP0432 q cutF a readF):=
  actualOldNativeBareProjectionShape432 cutF p.Vf q.Vf readF 1 a
def actualOldNativeFirstP1Shape432:
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedP1432 p cutF a readVs)
      (actualOldNativeFirstAlignedP1432 q cutF a readVs):=
  actualOldNativeBareProjectionShape432 cutF p.Vstar q.Vstar readVs 1 a
def actualOldNativeFirstHShape432:
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedH432 L hL p cutC η K a readC)
      (actualOldNativeFirstAlignedH432 L hL q cutC η K a readC):=
  actualOldNativeBandProjectionShape432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth)
    (actualOldNativeOccupiedSpinFourier432 L hL .smooth) p.Ustar q.Ustar cutC η K readC L a


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedP0Shape432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstHShape432

/-! Exact fixed native chronological first-stage primitive shapes,
including full grouped raw-flat residual and common corrector series.
Each held draw evaluates the same actual formula at a different
corrected raw gauge; geometry/reads/weights remain identical; no
numerical coefficient equality asserted. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
open ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)

def actualOldNativeFirstRawProductShape432(z w ζ ξ:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedPairedProduct432 L hL hn p cutF cutC η K a readX readF readC z ζ).raw
      (actualOldNativeFirstAlignedPairedProduct432 L hL hn q cutF cutC η K a readX readF readC w ξ).raw:=
  actualOldNativeCompressionProductShape432 (actualOldNativeFirstSShape432 L hL hn p q cutF a readX)
    (actualOldNativeFirstAlignedP0Shape432 p q cutF a readF) (refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))
    (actualOldNativeFirstHShape432 L hL p q cutC η K a readC)
    (actualOldNativeCorrectorShape432 1 L (by decide) hL hn ζ ξ p.Vcolumn q.Vcolumn cutF readX a) z w ζ ξ

def actualOldNativeFirstResidualShape432(z w ζ ξ:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedResidual432 L hL hn p cutF cutC η K a readX readF readC z ζ)
      (actualOldNativeFirstAlignedResidual432 L hL hn q cutF cutC η K a readX readF readC w ξ):=
  actualOldNativeCompressionResidualShape432
    (actualOldNativeFirstRawProductShape432 L hL hn p q cutF cutC η K a readX readF readC z w ζ ξ) L hL hn p.Vcolumn q.Vcolumn readX a

def actualOldNativeFirstResolventShape432(z w ζ ξ:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedResolvent432 L hL hn p cutF cutC η K a readX readF readC z ζ)
      (actualOldNativeFirstAlignedResolvent432 L hL hn q cutF cutC η K a readX readF readC w ξ):=
  mul (actualOldNativeCorrectorShape432 1 L (by decide) hL hn ζ ξ p.Vcolumn q.Vcolumn cutF readX a)
    (series _ _ (fun k=>pow (actualOldNativeFirstResidualShape432 L hL hn p q cutF cutC η K a readX readF readC z w ζ ξ) k))


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstResolventShape432

/-! Exact fixed native chronological first-stage primitive shapes,
including full grouped raw-flat residual and common corrector series.
Each held draw evaluates the same actual formula at a different
corrected raw gauge; geometry/reads/weights remain identical; no
numerical coefficient equality asserted. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
open ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)

def actualOldNativeFirstKTShape432(z w:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFirstAlignedKT432 L hL hn p cutF cutC η K a readX readF readC z)
      (actualOldNativeFirstAlignedKT432 L hL hn q cutF cutC η K a readX readF readC w):=by
  let hS:=actualOldNativeFirstSShape432 L hL hn p q cutF a readX
  let hP:=actualOldNativeFirstAlignedP0Shape432 p q cutF a readF
  let hH:=actualOldNativeFirstHShape432 L hL p q cutC η K a readC
  let hR:=actualOldNativeFirstResolventShape432 L hL hn p q cutF cutC η K a readX readF readC z w 0 0
  exact actualOldNativeRowsShape432
    (mul (mul hP ((actualOldNativeAFShape432 hS (star z) (star w)).mul (refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read))).adj) hR)
    (mul (mul ((refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)).add (hH.scale (-1) (-1))) (actualOldNativeAGShape432 hS (star z) (star w)).adj) hR)


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstKTShape432

/-! Exact fixed native chronological first-stage primitive shapes,
including full grouped raw-flat residual and common corrector series.
Each held draw evaluates the same actual formula at a different
corrected raw gauge; geometry/reads/weights remain identical; no
numerical coefficient equality asserted. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualGeneratedSeedGeometry851
open ActualOldNativeFixedCountableShape432
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(p q:ActualOldNativeHeldPair432 n m)
variable (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
variable (readX readF readVs:Link n→List Read)(readC:Link m→List Read)

def actualOldNativeFirstPrimitiveShape432(z w:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeFirstAlignedPrimitivePaths432 L hL hn p cutF cutC η K a readX readF readVs readC z)
      (actualOldNativeFirstAlignedPrimitivePaths432 L hL hn q cutF cutC η K a readX readF readVs readC w):=
  actualOldNativeDistinctP1PrimitiveShape432
    (P0:=actualOldNativeFirstAlignedP0432 p cutF a readF)
    (P0':=actualOldNativeFirstAlignedP0432 q cutF a readF)
    (actualOldNativeFirstSShape432 L hL hn p q cutF a readX)
    (actualOldNativeFirstP1Shape432 p q cutF a readVs)
    (actualOldNativeFirstHShape432 L hL p q cutC η K a readC)
    (actualOldNativeFirstKTShape432 L hL hn p q cutF cutC η K a readX readF readC z w) z w
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstPrimitiveShape432

/-! Original exact first sharp open-end path bank. Subtract full flat
factorized product at its physical lift before taking abs, then add the
same original free cell end Fourier path once. Separate P1 unaffected.
No assertion of sharp row norm without actual uniform estimates. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

def actualOldNativeFirstAlignedSharpWickPaths432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (p:ActualOldNativeHeldPair432 n m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF readVs:Link n→List Read)(readC:Link m→List Read)(z:ℂ):ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  let raw:=actualOldNativeFirstAlignedPrimitivePaths432 L hL hn p cutF cutC η K a readX readF readVs readC z
  let zero:ActualOldNativeHeldPair432 n m:=⟨fun _=>1,fun _=>1,fun _=>1,fun _=>1⟩
  let flat:=actualOldNativeFirstAlignedPrimitivePaths432 L hL hn zero cutF cutC η K a readX readF readVs readC 0
  let hs:=actualOldNativeFirstPrimitiveShape432 L hL hn p zero cutF cutC η K a readX readF readVs readC z 0
  actualOldNativeReplaceSharpEndBank432 L hL hn raw flat hs p.Vcolumn cutF readX a
/-- Actual SHARP original first path shapes for all nine banks across
two actual held repaired native fields, same lift/read/weight with
variable numerical path coefficients, no assumed identical Wick read. -/
def actualOldNativeFirstAlignedSharpShape432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (p q:ActualOldNativeHeldPair432 n m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF readVs:Link n→List Read)(readC:Link m→List Read)(z w:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeFirstAlignedSharpWickPaths432 L hL hn p cutF cutC η K a readX readF readVs readC z)
      (actualOldNativeFirstAlignedSharpWickPaths432 L hL hn q cutF cutC η K a readX readF readVs readC w):=by
  let zero:ActualOldNativeHeldPair432 n m:=⟨fun _=>1,fun _=>1,fun _=>1,fun _=>1⟩
  let h:=actualOldNativeFirstPrimitiveShape432 L hL hn p q cutF cutC η K a readX readF readVs readC z w
  let hp:=actualOldNativeFirstPrimitiveShape432 L hL hn p zero cutF cutC η K a readX readF readVs readC z 0
  let hq:=actualOldNativeFirstPrimitiveShape432 L hL hn q zero cutF cutC η K a readX readF readVs readC w 0
  exact actualOldNativeReplaceSharpEndShape432 L hL hn h hp hq p.Vcolumn q.Vcolumn cutF readX a
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedSharpWickPaths432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedSharpShape432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000
variable {n m:ℕ}[NeZero n][NeZero m]{Read Z:Type}[MeasurableSpace Z]
theorem actualOldNativeFirstAlignedSharpCoeffMeasurable432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p0:ActualOldNativeHeldPair432 n m)(p:Z→ActualOldNativeHeldPair432 n m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF readVs:Link n→List Read)(readC:Link m→List Read)(z w:ℂ)
    (hU:Measurable (fun t=>(p t).Vcolumn))(hV:Measurable (fun t=>(p t).Vf))
    (hX:Measurable (fun t=>(p t).Vstar))(hW:Measurable (fun t=>(p t).Ustar)):
    ActualOldNativePrimitiveCoeffMeasurable432
      (actualOldNativeFirstAlignedSharpWickPaths432 L hL hn p0 cutF cutC η K a readX readF readVs readC z)
      (fun t=>actualOldNativeFirstAlignedSharpWickPaths432 L hL hn (p t) cutF cutC η K a readX readF readVs readC w)
      (fun t=>actualOldNativeFirstAlignedSharpShape432 L hL hn p0 (p t) cutF cutC η K a readX readF readVs readC z w):=
  actualOldNativeFirstPhysicalSharpCoeffMeasurable432 L hL hn cutF cutC η K a readX readF readVs readC
    p0.Vcolumn p0.Vf p0.Vstar p0.Ustar (fun t=>(p t).Vcolumn) (fun t=>(p t).Vf) (fun t=>(p t).Vstar) (fun t=>(p t).Ustar)
    hU hV hX hW z w
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedSharpCoeffMeasurable432
