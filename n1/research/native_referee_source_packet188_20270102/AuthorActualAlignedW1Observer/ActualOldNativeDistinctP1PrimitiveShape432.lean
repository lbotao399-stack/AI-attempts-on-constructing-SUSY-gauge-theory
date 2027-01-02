import ActualOldNativeFirstAlignedKTShape432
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

structure ActualOldNativePrimitiveShape432(A B:ActualOldNativePhysicalWickPrimitiveBank432 n m Read) where
  plus:ActualOldNativeFixedCountableShape432 A.Pplus B.Pplus
  J:ActualOldNativeFixedCountableShape432 A.J B.J
  minus:ActualOldNativeFixedCountableShape432 A.Pminus B.Pminus
  P:ActualOldNativeFixedCountableShape432 A.P B.P
  Pc:ActualOldNativeFixedCountableShape432 A.Pc B.Pc
  M0:ActualOldNativeFixedCountableShape432 A.M0 B.M0
  Mc:ActualOldNativeFixedCountableShape432 A.Mc B.Mc
  Ep:ActualOldNativeFixedCountableShape432 A.Ep B.Ep
  Eh:ActualOldNativeFixedCountableShape432 A.Eh B.Eh

def actualOldNativeDistinctP1PrimitiveShape432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P0 P0' P1 P1':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {KT KT':ActualCountableColorPath (ActualOldNativeSpinSite432 n⊕ActualOldNativeSpinSite432 m) (ActualOldNativeSpinCompression432 n m) Read}
    (hS:ActualOldNativeFixedCountableShape432 S S')(hP1:ActualOldNativeFixedCountableShape432 P1 P1')
    (hH:ActualOldNativeFixedCountableShape432 H H')(hKT:ActualOldNativeFixedCountableShape432 KT KT')(z w:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeBuildDistinctP1Wick432 S ActualCountableColorPath.one P0 P1 H KT z)
      (actualOldNativeBuildDistinctP1Wick432 S' ActualCountableColorPath.one P0' P1' H' KT' w):=by
  let hAF:=actualOldNativeAFShape432 hS z w
  let hAG:=actualOldNativeAGShape432 hS z w
  let hLeft:=actualOldNativeLeftShape432 hKT
  let hRight:=actualOldNativeRightShape432 hKT
  let hM0:=((refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)).mul hLeft).mul hAF
  exact ⟨refl _,refl _,refl _,hP1,(refl _).add (hP1.scale (-1) (-1)),hM0,
    (refl _).add (hM0.scale (-1) (-1)),hRight.mul hAF,(((refl (ActualCountableColorPath.one : ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)).mul hLeft).mul hAG).mul hH⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDistinctP1PrimitiveShape432
