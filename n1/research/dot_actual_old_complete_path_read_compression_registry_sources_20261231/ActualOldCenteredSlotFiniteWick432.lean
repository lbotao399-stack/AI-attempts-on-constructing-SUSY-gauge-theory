import ActualOldPhysicalReadToken432
import ActualFiniteColorPathReadRegistry432
import ActualThreeListAssignmentReadRegistry432

/-! Literal original OLD native raw Slot N.val → actual centered
physical Fourier slot. Preserve the original siteEquiv/cut
and exact centered translation; no author target Slot substitution,
no hard-two factor and no extra AP phase. Resolves the actual
countable variable-order old Wick bank to the actual original
finite PathMatrix and its companion read map. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 OriginalActualCompletePathMatrix948
  OriginalActualThreeListOpenPairPaths851 OriginalActualThreeListArgumentMatrices948
noncomputable section

variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldCenteredFineSlotEquiv432(cut:Paper.Lattice N):
    XuGap.ActualFiniteSU2OverlapU01.Slot N.val≃(SpinSite N×Fin 3) where
  toFun p:=((actualCenteredFineCoord N L cut (siteEquiv N cut p.1),p.2.1),p.2.2)
  invFun q:=((siteEquiv N cut).symm (q.1.1+actualCenteredFineShift N L cut),q.1.2,q.2)
  left_inv p:=by
    rcases p with ⟨x,s,c⟩
    simp [actualCenteredFineCoord,sub_add_cancel]
  right_inv q:=by
    rcases q with ⟨⟨x,s⟩,c⟩
    simp [actualCenteredFineCoord,add_sub_cancel_right]

def actualOldCenteredCoarseSlotEquiv432(cut:Paper.Lattice M):
    XuGap.ActualFiniteSU2OverlapU01.Slot M.val≃(SpinSite M×Fin 3) where
  toFun p:=((actualCenteredCoarseCoord M cut (siteEquiv M cut p.1),p.2.1),p.2.2)
  invFun q:=((siteEquiv M cut).symm (q.1.1+actualCenteredCoarseShift M cut),q.1.2,q.2)
  left_inv p:=by
    rcases p with ⟨x,s,c⟩
    simp [actualCenteredCoarseCoord,sub_add_cancel]
  right_inv q:=by
    rcases q with ⟨⟨x,s⟩,c⟩
    simp [actualCenteredCoarseCoord,add_sub_cancel_right]

variable {Read:Type}

/-- Genuine finite selected path lists, separately for the
actual raw, inherited, comparison and occupied primitives.
Actual scalar/graph factors are not collapsed into this bank. -/
structure ActualOldPrimitiveFiniteSelection432 (W:ActualPhysicalWickPrimitiveBank N M Read) where
  Pplus:∀i j,Finset (W.Pplus.Path i j)
  J:∀i j,Finset (W.J.Path i j)
  Pminus:∀i j,Finset (W.Pminus.Path i j)
  P:∀i j,Finset (W.P.Path i j)
  Pc:∀i j,Finset (W.Pc.Path i j)
  M0:∀i j,Finset (W.M0.Path i j)
  Mc:∀i j,Finset (W.Mc.Path i j)
  Ep:∀i j,Finset (W.Ep.Path i j)
  Eh:∀i j,Finset (W.Eh.Path i j)

/-- Numeric coefficient bank paired with its exact selected
path read decoder. Same actual path type in both fields. -/
structure ActualOldResolvedPath432 (I J Read:Type) where
  bank:PathMatrix I J
  reads:ActualPathReadRegistry432 bank Read

def actualOldResolvedColorPath432 {I J K Q:Type}
    (A:ActualCountableColorPath I J Read)(keep:∀i j,Finset (A.Path i j))
    (f:K≃I×Fin 3)(g:Q≃J×Fin 3):ActualOldResolvedPath432 K Q Read where
  bank:=actualFinitePathReindex432 (actualFiniteColorPathMatrix432 A keep) f g
  reads:=actualFinitePathReindexReads432 (actualFiniteColorPathReads432 A keep) f g

structure ActualOldResolvedWick432 (N M:ℕ+)(Read:Type) where
  Pplus J Pminus P Pc M0 Mc:
    ActualOldResolvedPath432 (XuGap.ActualFiniteSU2OverlapU01.Slot N.val)
      (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read
  Ep:ActualOldResolvedPath432 (XuGap.ActualFiniteSU2OverlapU01.Slot M.val)
    (XuGap.ActualFiniteSU2OverlapU01.Slot N.val) Read
  Eh:ActualOldResolvedPath432 (XuGap.ActualFiniteSU2OverlapU01.Slot N.val)
    (XuGap.ActualFiniteSU2OverlapU01.Slot M.val) Read

/-- Direct resolution of the actual W field of old selected
held bundle. All finite keeps retain their original labels. -/
def actualOldResolveWick432 (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (W:ActualPhysicalWickPrimitiveBank N M Read)
    (keep:ActualOldPrimitiveFiniteSelection432 N M W):
    ActualOldResolvedWick432 N M Read:=
  let f:=actualOldCenteredFineSlotEquiv432 N L cutF
  let g:=actualOldCenteredCoarseSlotEquiv432 M cutC
  ⟨actualOldResolvedColorPath432 W.Pplus keep.Pplus f f,
    actualOldResolvedColorPath432 W.J keep.J f f,
    actualOldResolvedColorPath432 W.Pminus keep.Pminus f f,
    actualOldResolvedColorPath432 W.P keep.P f f,
    actualOldResolvedColorPath432 W.Pc keep.Pc f f,
    actualOldResolvedColorPath432 W.M0 keep.M0 f f,
    actualOldResolvedColorPath432 W.Mc keep.Mc f f,
    actualOldResolvedColorPath432 W.Ep keep.Ep g f,
    actualOldResolvedColorPath432 W.Eh keep.Eh f g⟩

/-- The numeric generated O and C are now the existing actual
ordered three-list maps on the true resolved old primitive fields,
and their support decoders use the same exact dependent labels. -/
def actualOldResolvedOpen432 (W:ActualOldResolvedWick432 N M Read):
    ActualOldResolvedPath432 (ActualSlots (XuGap.ActualFiniteSU2OverlapU01.Slot N.val))
      (SignedSlot (XuGap.ActualFiniteSU2OverlapU01.Slot M.val)) Read where
  bank:=actualOpenPath W.Pplus.bank W.J.bank W.Pc.bank W.Pminus.bank W.P.bank W.Ep.bank W.Eh.bank
  reads:=ActualPathReadRegistry432.actualOpenReads432
    W.Pplus.reads W.J.reads W.Pc.reads W.Pminus.reads W.P.reads W.Ep.reads W.Eh.reads

def actualOldResolvedPair432 (W:ActualOldResolvedWick432 N M Read):
    ActualOldResolvedPath432 (ActualSlots (XuGap.ActualFiniteSU2OverlapU01.Slot N.val))
      (ActualSlots (XuGap.ActualFiniteSU2OverlapU01.Slot N.val)) Read where
  bank:=actualContinuedPairPath W.Pplus.bank W.J.bank W.Pc.bank W.Pminus.bank W.P.bank W.M0.bank W.Mc.bank
  reads:=ActualPathReadRegistry432.actualPairReads432
    W.Pplus.reads W.J.reads W.Pc.reads W.Pminus.reads W.P.reads W.M0.reads W.Mc.reads

end
end Step17Source.Occupied.Marked
