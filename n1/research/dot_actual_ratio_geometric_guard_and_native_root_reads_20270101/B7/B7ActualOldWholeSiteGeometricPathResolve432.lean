import B7ActualOldResolvedWickSiteCommonExternalFiber432
import B7ActualOldAntiPathGeometricFlip432

/-! Concrete original whole-site path labels: canonical spin/color
zero is only a geometry anchor. Actual numerical slot resolves
the same finite physical path and exact read/weight. The numerical
coefficient is always evaluated at the actual slot, not at anchor.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldSiteSlotAnchor432 {n:ℕ}(x:Site n):Slot n:=(x,0,0)
def actualOldSignedSiteAnchor432 {n:ℕ}(x:SignedSlot (Site n)):SignedSlot (Slot n):=
  x.map actualOldSiteSlotAnchor432 actualOldSiteSlotAnchor432
def actualOldThreeListSiteAnchor432 {n:ℕ}(x:ActualSlots (Site n)):ActualSlots (Slot n):=
  x.map actualOldSiteSlotAnchor432 (fun e=>e.map actualOldSignedSiteAnchor432 actualOldSignedSiteAnchor432)

theorem actualOldSignedSiteAnchorRight432 {n:ℕ}(x:SignedSlot (Site n)):
    actualOldSignedSite432 (actualOldSignedSiteAnchor432 x)=x:=by
  cases x <;> rfl

theorem actualOldThreeListSiteAnchorRight432(x:ActualSlots (Site N.val)):
    actualOldWholeSiteThreeListSlot432 (actualOldThreeListSiteAnchor432 x)=x:=by
  rcases x with x|(x|x)
  · rfl
  · cases x <;> rfl
  · cases x <;> rfl

variable (W:ActualOldResolvedWick432 N M Read)(w:ActualOldResolvedWickExternal432 W)
local notation "O"=>actualOldResolvedOpen432 W
local notation "C"=>actualOldResolvedPair432 W
local notation "site"=>actualOldWholeSiteThreeListSlot432
local notation "anchor"=>actualOldThreeListSiteAnchor432

/-- Same canonical physical geometric open label for every actual
external spin/color, with genuine signed target site. -/
abbrev ActualOldWholeSiteOpenPath432
    (x:ActualSlots (Site N.val))(y:SignedSlot (Site M.val)):=
  O.bank.Path (anchor x) (actualOldSignedSiteAnchor432 y)

abbrev ActualOldWholeSitePairPath432
    (x y:ActualSlots (Site N.val)):=
  C.bank.Path (anchor x) (anchor y)

def actualOldWholeSiteOpenPathResolve432
    (i:ActualSlots (Slot N.val))(j:SignedSlot (Slot M.val)):
    ActualOldWholeSiteOpenPath432 W (site i) (actualOldSignedSite432 j)≃O.bank.Path i j:=
  (actualOldResolvedOpenExternal432 w).shape _ i _ j
    (actualOldThreeListSiteAnchorRight432 _) (actualOldSignedSiteAnchorRight432 _)

def actualOldWholeSitePairPathResolve432(i j:ActualSlots (Slot N.val)):
    ActualOldWholeSitePairPath432 W (site i) (site j)≃C.bank.Path i j:=
  (actualOldResolvedPairExternal432 w).shape _ i _ j
    (actualOldThreeListSiteAnchorRight432 _) (actualOldThreeListSiteAnchorRight432 _)

theorem actualOldWholeSiteOpenPathRead432
    (i:ActualSlots (Slot N.val))(j:SignedSlot (Slot M.val))
    (p:ActualOldWholeSiteOpenPath432 W (site i) (actualOldSignedSite432 j)):
    O.reads (anchor (site i)) (actualOldSignedSiteAnchor432 (actualOldSignedSite432 j)) p=
      O.reads i j (actualOldWholeSiteOpenPathResolve432 W w i j p):=
  (actualOldResolvedOpenExternal432 w).sameRead _ _ _ _ _ _ p

theorem actualOldWholeSiteOpenPathWeight432
    (i:ActualSlots (Slot N.val))(j:SignedSlot (Slot M.val))
    (p:ActualOldWholeSiteOpenPath432 W (site i) (actualOldSignedSite432 j)):
    O.bank.weight (anchor (site i)) (actualOldSignedSiteAnchor432 (actualOldSignedSite432 j)) p=
      O.bank.weight i j (actualOldWholeSiteOpenPathResolve432 W w i j p):=
  (actualOldResolvedOpenExternal432 w).sameWeight _ _ _ _ _ _ p

theorem actualOldWholeSitePairPathRead432(i j:ActualSlots (Slot N.val))
    (p:ActualOldWholeSitePairPath432 W (site i) (site j)):
    C.reads (anchor (site i)) (anchor (site j)) p=
      C.reads i j (actualOldWholeSitePairPathResolve432 W w i j p):=
  (actualOldResolvedPairExternal432 w).sameRead _ _ _ _ _ _ p

theorem actualOldWholeSitePairPathWeight432(i j:ActualSlots (Slot N.val))
    (p:ActualOldWholeSitePairPath432 W (site i) (site j)):
    C.bank.weight (anchor (site i)) (anchor (site j)) p=
      C.bank.weight i j (actualOldWholeSitePairPathResolve432 W w i j p):=
  (actualOldResolvedPairExternal432 w).sameWeight _ _ _ _ _ _ p

/-- Underlying exact ordered source list retained by continuedPath. -/
def actualOldResolvedOrderedPair432:
    ActualOldResolvedPath432 (ActualSlots (Slot N.val)) (ActualSlots (Slot N.val)) Read where
  bank:=orderedPath (actualRemovalPath W.Pminus.bank W.P.bank) W.M0.bank W.Mc.bank
    (actualCreationPath W.Pplus.bank W.J.bank W.Pc.bank)
  reads:=ActualPathReadRegistry432.ordered
    (ActualPathReadRegistry432.actualRemovalReads432 W.Pminus.reads W.P.reads)
    W.M0.reads W.Mc.reads
    (ActualPathReadRegistry432.actualCreationReads432 W.Pplus.reads W.J.reads W.Pc.reads)

def actualOldContinuedPairSameListFlip432(i j:ActualSlots (Slot N.val))
    (h:actualSide i=actualSide j):C.bank.Path i j≃C.bank.Path j i:=by
  let R:=actualOldResolvedOrderedPair432 W
  change (chooseSource actualSide R.bank i j).Path i j≃(chooseSource actualSide R.bank j i).Path j i
  simpa only [chooseSource,if_pos h,if_pos h.symm] using
    actualOldAntiPathGeometricFlip432 R.bank i j

theorem actualOldContinuedPairSameListFlipRead432(i j:ActualSlots (Slot N.val))
    (h:actualSide i=actualSide j)(p:C.bank.Path i j):
    C.reads i j p=C.reads j i (actualOldContinuedPairSameListFlip432 W i j h p):=by
  let R:=actualOldResolvedOrderedPair432 W
  simpa [actualOldResolvedPair432,actualContinuedPairPath,actualOldResolvedOrderedPair432,
    ActualPathReadRegistry432.actualPairReads432,ActualPathReadRegistry432.continued,
    continuedPath,chooseSource,h,h.symm,actualOldContinuedPairSameListFlip432] using
      actualOldAntiPathGeometricFlipRead432 R.bank R.reads i j p

theorem actualOldContinuedPairSameListFlipCoeff432(i j:ActualSlots (Slot N.val))
    (h:actualSide i=actualSide j)(p:C.bank.Path i j):
    C.bank.coef i j p= -C.bank.coef j i (actualOldContinuedPairSameListFlip432 W i j h p):=by
  let R:=actualOldResolvedOrderedPair432 W
  simpa [actualOldResolvedPair432,actualContinuedPairPath,actualOldResolvedOrderedPair432,
    continuedPath,chooseSource,h,h.symm,actualOldContinuedPairSameListFlip432] using
      actualOldAntiPathGeometricFlipCoeff432 R.bank i j p

end
end Step17Source.Occupied.Marked
