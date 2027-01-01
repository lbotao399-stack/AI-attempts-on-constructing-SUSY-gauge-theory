import B7ActualOldResolvedPathExternalFiber432
import ActualOldWholeSiteTensorDecorationResolution432

/-! Literal finite old physical O/C path-label geometry from the
same nine resolved actual primitives. All signed/list/site tags
retained; the original physical whole-site tensor decisions are
made on these path keys before numerical coordinate matching.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
  OriginalActualThreeListPhysicalPaths851 OriginalActualThreeListOpenPairPaths851
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>ActualOldResolvedExternalFiber432
local notation "f"=>Slot N.val
local notation "c"=>Slot M.val

structure ActualOldResolvedWickExternal432 (W:ActualOldResolvedWick432 N M Read) where
  plus:F W.Pplus Prod.fst Prod.fst
  J:F W.J Prod.fst Prod.fst
  minus:F W.Pminus Prod.fst Prod.fst
  projection:F W.P Prod.fst Prod.fst
  complement:F W.Pc Prod.fst Prod.fst
  internal:F W.M0 Prod.fst Prod.fst
  internalComplement:F W.Mc Prod.fst Prod.fst
  particle:F W.Ep Prod.fst Prod.fst
  hole:F W.Eh Prod.fst Prod.fst

variable {W:ActualOldResolvedWick432 N M Read}(w:ActualOldResolvedWickExternal432 W)

def actualOldResolvedCreationExternal432:
    F (⟨actualCreationPath W.Pplus.bank W.J.bank W.Pc.bank,
      ActualPathReadRegistry432.actualCreationReads432 W.Pplus.reads W.J.reads W.Pc.reads⟩:
      ActualOldResolvedPath432 f (ActualSlots f) Read)
      Prod.fst actualOldWholeSiteThreeListSlot432:=
  let o:=ActualOldResolvedExternalFiber432.one (Read:=Read) (Prod.fst : f→Site N.val)
  let z:=ActualOldResolvedExternalFiber432.zero (Read:=Read)
    (Prod.fst : f→Site N.val) (Prod.fst : f→Site N.val)
  (w.plus.mul w.J).transpose.col ((w.complement.col z).col (o.col z))

def actualOldResolvedRemovalExternal432:
    F (⟨actualRemovalPath W.Pminus.bank W.P.bank,
      ActualPathReadRegistry432.actualRemovalReads432 W.Pminus.reads W.P.reads⟩:
      ActualOldResolvedPath432 (ActualSlots f) f Read)
      actualOldWholeSiteThreeListSlot432 Prod.fst:=
  let o:=ActualOldResolvedExternalFiber432.one (Read:=Read) (Prod.fst : f→Site N.val)
  let z:=ActualOldResolvedExternalFiber432.zero (Read:=Read)
    (Prod.fst : f→Site N.val) (Prod.fst : f→Site N.val)
  w.minus.row ((z.row w.projection.adj).row (z.row o))

def actualOldResolvedOpenExternal432:
    F (actualOldResolvedOpen432 W)
      actualOldWholeSiteThreeListSlot432 actualOldSignedSite432:=
  ((w.particle.mul (actualOldResolvedCreationExternal432 w)).transpose).col
    ((actualOldResolvedRemovalExternal432 w).mul w.hole)

/-- No use of coordinate order in choosing the same-list branch.
This exact list tag is a condition on physical geometry. -/
theorem actualOldWholeSiteThreeListSide432(i j:ActualSlots f)
    (h:actualOldWholeSiteThreeListSlot432 i=actualOldWholeSiteThreeListSlot432 j):
    actualSide i=actualSide j:=by
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;>
    simp_all [actualOldWholeSiteThreeListSlot432,actualSide]

def actualOldResolvedPairExternal432:
    F (actualOldResolvedPair432 W)
      actualOldWholeSiteThreeListSlot432 actualOldWholeSiteThreeListSlot432:=
  let y:=actualOldResolvedRemovalExternal432 w
  let x:=actualOldResolvedCreationExternal432 w
  let ordered:=((y.mul w.internal).mul x).transpose.add ((y.mul w.internalComplement).mul x)
  ordered.continued actualSide actualOldWholeSiteThreeListSide432

end
end Step17Source.Occupied.Marked
