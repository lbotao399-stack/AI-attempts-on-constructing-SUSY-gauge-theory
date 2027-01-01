import B7ActualOldResolvedCommonKeepExternalFiber432

/-! Actual old finite shared geometric nine-bank selection.
The literal existing actual old centered physical slot reindex
is applied after the genuine path shape. This selects a cofinal
geometric truncation of the original full path banks from the
start, not a claim arbitrary earlier finite keeps have equal graph.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldPhysicalSiteSpinZero432 {N:ℕ+}(x:Paper.Lattice N):SpinSite N:=(x,0)

abbrev ActualOldPhysicalSitePathKeep432
    (A:ActualCountableColorPath (SpinSite N) (SpinSite M) Read):=
  ∀x:Paper.Lattice N,∀y:Paper.Lattice M,
    Finset (A.Path (actualOldPhysicalSiteSpinZero432 x) (actualOldPhysicalSiteSpinZero432 y))

structure ActualOldWickSiteCommonKeep432 (W:ActualPhysicalWickPrimitiveBank N M Read) where
  Pplus:ActualOldPhysicalSitePathKeep432 W.Pplus
  J:ActualOldPhysicalSitePathKeep432 W.J
  Pminus:ActualOldPhysicalSitePathKeep432 W.Pminus
  P:ActualOldPhysicalSitePathKeep432 W.P
  Pc:ActualOldPhysicalSitePathKeep432 W.Pc
  M0:ActualOldPhysicalSitePathKeep432 W.M0
  Mc:ActualOldPhysicalSitePathKeep432 W.Mc
  Ep:ActualOldPhysicalSitePathKeep432 W.Ep
  Eh:ActualOldPhysicalSitePathKeep432 W.Eh

def actualOldPhysicalSitePullKeep432
    {A:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (a:ActualOldColorPathExternalFiber432 A Prod.fst Prod.fst)
    (K:ActualOldPhysicalSitePathKeep432 A):
    ∀i j,Finset (A.Path i j):=
  actualOldCommonTensorSourceKeep432 A Prod.fst Prod.fst a
    actualOldPhysicalSiteSpinZero432 actualOldPhysicalSiteSpinZero432
    (fun _=>rfl) (fun _=>rfl) K

variable {W:ActualPhysicalWickPrimitiveBank N M Read}
variable (w:ActualOldWickPrimitiveExternal432 W)(K:ActualOldWickSiteCommonKeep432 W)

def actualOldWickSiteCommonSelection432:ActualOldPrimitiveFiniteSelection432 N M W:=
  ⟨actualOldPhysicalSitePullKeep432 w.plus K.Pplus,
   actualOldPhysicalSitePullKeep432 w.J K.J,
   actualOldPhysicalSitePullKeep432 w.minus K.Pminus,
   actualOldPhysicalSitePullKeep432 w.projection K.P,
   actualOldPhysicalSitePullKeep432 w.complement K.Pc,
   actualOldPhysicalSitePullKeep432 w.internal K.M0,
   actualOldPhysicalSitePullKeep432 w.internalComplement K.Mc,
   actualOldPhysicalSitePullKeep432 w.particle K.Ep,
   actualOldPhysicalSitePullKeep432 w.hole K.Eh⟩

def actualOldResolvedSiteCommonPrimitive432 {N M:ℕ+}
    [NeZero N.val][NeZero M.val]
    {A:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (a:ActualOldColorPathExternalFiber432 A Prod.fst Prod.fst)
    (K:ActualOldPhysicalSitePathKeep432 A)
    (f:Slot N.val≃SpinSite N×Fin 3)(g:Slot M.val≃SpinSite M×Fin 3)
    (hf:∀i j:Slot N.val,i.1=j.1→(f i).1.1=(f j).1.1)
    (hg:∀i j:Slot M.val,i.1=j.1→(g i).1.1=(g j).1.1):
    ActualOldResolvedExternalFiber432
      (actualOldResolvedColorPath432 A (actualOldPhysicalSitePullKeep432 a K) f g)
      Prod.fst Prod.fst:=
  (actualOldResolvedColorCommonKeepExternal432 A Prod.fst Prod.fst a
    actualOldPhysicalSiteSpinZero432 actualOldPhysicalSiteSpinZero432
    (fun _=>rfl) (fun _=>rfl) K f g).changeGeometry Prod.fst Prod.fst hf hg

theorem actualOldCenteredFineSlotSiteEq432(L:ℕ)(cut:Paper.Lattice N)(i j:Slot N.val)
    (h:i.1=j.1):
    (actualOldCenteredFineSlotEquiv432 N L cut i).1.1=
      (actualOldCenteredFineSlotEquiv432 N L cut j).1.1:=by
  simp [actualOldCenteredFineSlotEquiv432,h]

theorem actualOldCenteredCoarseSlotSiteEq432(cut:Paper.Lattice M)(i j:Slot M.val)
    (h:i.1=j.1):
    (actualOldCenteredCoarseSlotEquiv432 M cut i).1.1=
      (actualOldCenteredCoarseSlotEquiv432 M cut j).1.1:=by
  simp [actualOldCenteredCoarseSlotEquiv432,h]

/-- True old resolved W and exact physical shape, using same actual
finite labels and actual current centered coordinate cut. -/
def actualOldResolvedWickSiteCommonExternal432(L:ℕ)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M):
    ActualOldResolvedWickExternal432
      (actualOldResolveWick432 N M L cutF cutC W (actualOldWickSiteCommonSelection432 w K)):=
  let f:=actualOldCenteredFineSlotEquiv432 N L cutF
  let g:=actualOldCenteredCoarseSlotEquiv432 M cutC
  let hf:=actualOldCenteredFineSlotSiteEq432 L cutF
  let hg:=actualOldCenteredCoarseSlotSiteEq432 cutC
  ⟨actualOldResolvedSiteCommonPrimitive432 w.plus K.Pplus f f hf hf,
    actualOldResolvedSiteCommonPrimitive432 w.J K.J f f hf hf,
    actualOldResolvedSiteCommonPrimitive432 w.minus K.Pminus f f hf hf,
    actualOldResolvedSiteCommonPrimitive432 w.projection K.P f f hf hf,
    actualOldResolvedSiteCommonPrimitive432 w.complement K.Pc f f hf hf,
    actualOldResolvedSiteCommonPrimitive432 w.internal K.M0 f f hf hf,
    actualOldResolvedSiteCommonPrimitive432 w.internalComplement K.Mc f f hf hf,
    actualOldResolvedSiteCommonPrimitive432 w.particle K.Ep g f hg hf,
    actualOldResolvedSiteCommonPrimitive432 w.hole K.Eh f g hf hg⟩

end
end Step17Source.Occupied.Marked
