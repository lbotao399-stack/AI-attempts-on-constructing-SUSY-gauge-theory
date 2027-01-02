import ActualOldNativeFirstAlignedResolventShape432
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
