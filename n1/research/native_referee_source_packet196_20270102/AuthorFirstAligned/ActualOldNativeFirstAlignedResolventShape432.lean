import ActualOldNativeFirstAlignedPrimitiveShapeCore432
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
