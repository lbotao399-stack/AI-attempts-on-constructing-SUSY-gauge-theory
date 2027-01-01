import ActualOldRatioExplicitZPhysicalSupport432
import B7ActualOldOptionalCurrentReadDispatcherFromSixNested432

/-! Literal B7 nested current ratio read dispatcher:
P=extra∪core, then fold every actual P.columns through its
full padded own-column source. Color-replacing one actual
ordered physical chain leaves physical dependencies
unchanged when the genuine extra guard/tag packet agrees
as specified. The exact resulting projected graph packet
is common, not inferred from matrix coefficient equality.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOrdinaryProjectedComponentWindow851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I Seed J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
  [Fintype J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (cutC:Paper.Lattice M)(w:Windows J (ActualOldFineCol432 N.val))(tc rsel:ℝ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val J
local notation "P" q=>actualOldAffinePaddedColumnFullCurrent432 T R sites r tree cutC w tc rsel q
local notation "Pu" Q=>actualOldRatioPaddedColumnUnion432 T R sites r tree cutC w tc rsel Q

/-- For any one literal union-valued packet field, exact
fold over the ordered original column list equals finite
union of its true source packets. No new recursive closure. -/
theorem actualOldRatioPacketFoldField432{D:Type}[DecidableEq D]
    (f:Packet→Finset D)
    (hf:∀a b,f(actualOldCurrentReadPacketUnion432 a b)=f a∪f b)
    (Q:List Col)(P0:Packet):
    f(Q.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (P c)) P0)=
      f P0∪Q.toFinset.biUnion(fun q=>f(P q)):=by
  classical
  induction Q generalizing P0 with
  | nil=>simp
  | cons q Q ih=>
    simp only [List.foldl_cons,ih,hf,List.toFinset_cons,Finset.biUnion_insert]
    exact Finset.union_assoc _ _ _

/-- Exact B7 fold rebind, componentwise. The column-only
source has empty standardized Z. Base columns are
absorbed because every actual padded own-window
contains its original center. -/
theorem actualOldRatioFullPacketFoldEq432(P0:Packet):
    P0.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (P c)) P0=
      actualOldCurrentReadPacketUnion432 P0 (Pu P0.columns):=by
  classical
  ext
  · simpa [actualOldRatioPaddedColumnUnion432,actualOldCurrentReadPacketUnion432] using
      actualOldRatioPacketFoldField432 T R sites r tree cutC w tc rsel (fun a=>a.raw)
        (fun _ _=>rfl) P0.columns.toList P0
  · simpa [actualOldRatioPaddedColumnUnion432,actualOldCurrentReadPacketUnion432] using
      actualOldRatioPacketFoldField432 T R sites r tree cutC w tc rsel (fun a=>a.held)
        (fun _ _=>rfl) P0.columns.toList P0
  · simpa [actualOldRatioPaddedColumnUnion432,actualOldCurrentReadPacketUnion432] using
      actualOldRatioPacketFoldField432 T R sites r tree cutC w tc rsel (fun a=>a.columns)
        (fun _ _=>rfl) P0.columns.toList P0
  · have h:=actualOldRatioPacketFoldField432 T R sites r tree cutC w tc rsel (fun a=>a.z)
        (fun _ _=>rfl) P0.columns.toList P0
    simpa [actualOldRatioPaddedColumnUnion432,actualOldCurrentReadPacketUnion432,
      actualOldAffinePaddedColumnNoZ432] using h
  · simpa [actualOldRatioPaddedColumnUnion432,actualOldCurrentReadPacketUnion432] using
      actualOldRatioPacketFoldField432 T R sites r tree cutC w tc rsel (fun a=>a.siteTags)
        (fun _ _=>rfl) P0.columns.toList P0
  · simpa [actualOldRatioPaddedColumnUnion432,actualOldCurrentReadPacketUnion432] using
      actualOldRatioPacketFoldField432 T R sites r tree cutC w tc rsel (fun a=>a.bondTags)
        (fun _ _=>rfl) P0.columns.toList P0

def actualOldRatioNestedCompletePacket432(extra:Packet)(a:RatioLabel Col J):Packet:=
  let P0:=actualOldCurrentReadPacketUnion432 extra
    {columns:=actualOldRatioFullNestedColumns432 T R sites r tree w.loc a,
      z:=(ratioEndpoints a).toFinset}
  P0.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (P c)) P0

/-- The actual same physical chain's complete core +
extra may differ in scalar indices only. Require original
extra raw/held/tag/physical column and physical Z query
receipts separately, not from arithmetic covariance.
The resulting full packets agree except scalar Z colors. -/
theorem actualOldRatioNestedCompletePacketColorBlind432
    (extra extra':Packet)(a b:RatioLabel Col J)
    (hKey:actualOldRatioPhysicalChainKey432 w.loc a=actualOldRatioPhysicalChainKey432 w.loc b)
    (hRaw:extra.raw=extra'.raw)(hHeld:extra.held=extra'.held)
    (hCol:extra.columns.image Prod.fst=extra'.columns.image Prod.fst)
    (hZ:extra.z.image (fun i=>(w.loc i).1)=extra'.z.image (fun i=>(w.loc i).1))
    (hSite:extra.siteTags=extra'.siteTags)(hBond:extra.bondTags=extra'.bondTags)
    (hEnd:((ratioEndpoints a).toFinset.image (fun i=>(w.loc i).1))=
      ((ratioEndpoints b).toFinset.image (fun i=>(w.loc i).1))):
    let Q:=actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra a
    let Q':=actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra' b
    Q.raw=Q'.raw∧Q.held=Q'.held∧Q.columns=Q'.columns∧
      Q.z.image (fun i=>(w.loc i).1)=Q'.z.image (fun i=>(w.loc i).1)∧
      Q.siteTags=Q'.siteTags∧Q.bondTags=Q'.bondTags:=by
  intro Q Q'
  let Pa:=actualOldCurrentReadPacketUnion432 extra
    ({columns:=actualOldRatioFullNestedColumns432 T R sites r tree w.loc a,z:=(ratioEndpoints a).toFinset}:Packet)
  let Pb:=actualOldCurrentReadPacketUnion432 extra'
    ({columns:=actualOldRatioFullNestedColumns432 T R sites r tree w.loc b,z:=(ratioEndpoints b).toFinset}:Packet)
  have hFull:=congrArg List.toFinset (actualOldRatioPhysicalChainFullReads432 w.loc a b hKey)
  have hLeft:=congrArg List.toFinset (actualOldRatioPhysicalChainLeftReads432 w.loc a b hKey)
  simp only [List.toFinset_map] at hFull hLeft
  have hColumns:Pa.columns.image Prod.fst=Pb.columns.image Prod.fst:=by
    unfold Pa Pb actualOldCurrentReadPacketUnion432
    simp only [Finset.image_union]
    rw [hCol,actualOldRatioNestedColumnsPhysicalColorBlind432 T R sites r tree w.loc a b hFull hLeft]
  have hP:=actualOldRatioPaddedColumnUnionColorBlind432 T R sites r tree cutC w tc rsel
    Pa.columns Pb.columns hColumns
  have ha:Pa.columns⊆(Pu Pa.columns).columns:=
    actualOldRatioCoreColumnsAbsorbed432 T R sites r tree cutC w tc rsel Pa.columns
  have hb:Pb.columns⊆(Pu Pb.columns).columns:=
    actualOldRatioCoreColumnsAbsorbed432 T R sites r tree cutC w tc rsel Pb.columns
  change _∧_∧_∧_∧_∧_
  unfold Q Q' actualOldRatioNestedCompletePacket432
  rw [actualOldRatioFullPacketFoldEq432,actualOldRatioFullPacketFoldEq432]
  change (actualOldCurrentReadPacketUnion432 Pa (Pu Pa.columns)).raw=
    (actualOldCurrentReadPacketUnion432 Pb (Pu Pb.columns)).raw∧_
  simp [actualOldCurrentReadPacketUnion432,actualOldRatioPaddedColumnUnion432,hRaw,hHeld,hSite,hBond,
    Pa,Pb,Finset.image_union,hZ,hEnd,Finset.union_eq_right.mpr ha,Finset.union_eq_right.mpr hb,hP]

/-- Direct original physical graph decoration formula
(B7 actualOldCurrentReadPacketDecorateFromSixNested432)
with its same fixed base record. No changed raw read. -/
def actualOldRatioPacketDecorate432(P0:Packet)(D:ActualOrdinaryDecoratedRead N.val M.val):
    ActualOrdinaryDecoratedRead N.val M.val:=
  {D with
    base:=D.base∪actualOldPhysicalLinkEndpoints432 P0.raw,
    windowReads:=D.windowReads∪P0.columns.image (fun c=>c.1.1)∪
      ((actualOldComponentCoordinates432 w P0.raw P0.z).biUnion w.patch).image (fun c=>c.1.1),
    outputSupport:=D.outputSupport∪
      ((actualOldPhysicalLinkEndpoints432 P0.held∪P0.siteTags∪
        actualOldPhysicalLinkEndpoints432 P0.bondTags).image toNativeSite)}

theorem actualOldRatioPacketDecorateColorBlind432(P0 P1:Packet)(D:ActualOrdinaryDecoratedRead N.val M.val)
    (hPatch:∀i j:J,(w.loc i).1=(w.loc j).1→w.patch i=w.patch j)
    (hRaw:P0.raw=P1.raw)(hHeld:P0.held=P1.held)(hCol:P0.columns=P1.columns)
    (hZ:P0.z.image (fun i=>(w.loc i).1)=P1.z.image (fun i=>(w.loc i).1))
    (hSite:P0.siteTags=P1.siteTags)(hBond:P0.bondTags=P1.bondTags):
    actualOldRatioPacketDecorate432 w P0 D=actualOldRatioPacketDecorate432 w P1 D:=by
  have hW:=actualOldRatioUsedWindowUnionColorBlind432 w P0.raw P0.z P1.z hZ hPatch
  unfold actualOldRatioPacketDecorate432
  rw [←hRaw,hHeld,hCol,hSite,hBond,hW]

end
end Step17Source.Occupied.Marked
