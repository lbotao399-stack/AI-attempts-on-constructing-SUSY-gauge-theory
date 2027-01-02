import ActualOldNativeFirstAlignedPrimitivePaths432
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

def actualOldNativeCompressionResidualShape432
    {A B:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read}
    (hRaw:ActualOldNativeFixedCountableShape432 A.raw B.raw)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeCompressionGroupedResidual432 A L hL hn U readMap a)
      (actualOldNativeCompressionGroupedResidual432 B L hL hn V readMap a) where
  shape:=hRaw.shape
  sameLift:=hRaw.sameLift
  sameReads i j p:=by
    change A.raw.reads i j p++(actualRouteReads _ (canonicalRoute (A.raw.lift i j p))).flatMap readMap=
      B.raw.reads i j (hRaw.shape i j p)++(actualRouteReads _ (canonicalRoute (B.raw.lift i j (hRaw.shape i j p)))).flatMap readMap
    rw [hRaw.sameReads,hRaw.sameLift]
  sameWeight i j p:=by
    change A.raw.weight i j p*Real.exp (a*(canonicalRoute (A.raw.lift i j p)).length)=
      B.raw.weight i j (hRaw.shape i j p)*Real.exp (a*(canonicalRoute (B.raw.lift i j (hRaw.shape i j p))).length)
    rw [hRaw.sameWeight,hRaw.sameLift]

def actualOldNativeRowsShape432{I J K:Type}{A B:ActualCountableColorPath I K Read}
    {C D:ActualCountableColorPath J K Read}
    (hA:ActualOldNativeFixedCountableShape432 A B)(hC:ActualOldNativeFixedCountableShape432 C D):
    ActualOldNativeFixedCountableShape432 (A.row C) (B.row D) where
  shape i j:=match i with
    | .inl q=>hA.shape q j
    | .inr q=>hC.shape q j
  sameLift i j p:=by cases i with
    | inl q=>exact hA.sameLift q j p
    | inr q=>exact hC.sameLift q j p
  sameReads i j p:=by cases i with
    | inl q=>exact hA.sameReads q j p
    | inr q=>exact hC.sameReads q j p
  sameWeight i j p:=by cases i with
    | inl q=>exact hA.sameWeight q j p
    | inr q=>exact hC.sameWeight q j p

def actualOldNativeLeftShape432 {I J K:Type}{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualOldNativeFixedCountableShape432 A B):ActualOldNativeFixedCountableShape432 A.left B.left:=
  ⟨fun i j=>h.shape (.inl i) j,fun i j p=>h.sameLift (.inl i) j p,
    fun i j p=>h.sameReads (.inl i) j p,fun i j p=>h.sameWeight (.inl i) j p⟩

def actualOldNativeRightShape432 {I J K:Type}{A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualOldNativeFixedCountableShape432 A B):ActualOldNativeFixedCountableShape432 A.right B.right:=
  ⟨fun i j=>h.shape (.inr i) j,fun i j p=>h.sameLift (.inr i) j p,
    fun i j p=>h.sameReads (.inr i) j p,fun i j p=>h.sameWeight (.inr i) j p⟩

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
