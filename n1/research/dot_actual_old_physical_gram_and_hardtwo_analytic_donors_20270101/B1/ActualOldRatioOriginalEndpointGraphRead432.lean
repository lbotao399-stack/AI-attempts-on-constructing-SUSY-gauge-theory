import ActualOldRatioCompletePacketProjectedColorRead432
import B7ActualOldOrdinaryNativeWindows432

/-! Actual physical chain key fixes the original physical
endpoint read list too. The existing old native midpoint
window is color blind on the active subtype literally.
Thus the exact B7 current nested ratio packet becomes the
same original decorated physical graph read on the genuine
common extra/guard/base source. Original explicit scalar
endpoint indices still remain for each numerical label.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualOrdinaryProjectedComponentWindow851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (cutC:Paper.Lattice M)(tc rsel:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local notation "Col"=>ActualOldFineCol432 N.val
local notation "w"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val Act

include T R in
theorem actualOldRatioPhysicalChainEndpointReads432(a b:RatioLabel Col Act)
    (h:actualOldRatioPhysicalChainKey432 w.loc a=actualOldRatioPhysicalChainKey432 w.loc b):
    (ratioEndpoints a).map (fun i=>(w.loc i).1)=(ratioEndpoints b).map (fun i=>(w.loc i).1):=by
  cases a <;> cases b <;> simp_all [actualOldRatioPhysicalChainKey432,ratioEndpoints]

include T R in
theorem actualOldRatioNativeWindowColorBlind432(i j:Act)(h:(w.loc i).1=(w.loc j).1):
    w.patch i=w.patch j:=by
  simpa [actualOldOrdinaryNativeWindows432] using
    congrArg (actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 step.L r)) h

/-- Exact same projected physical decorated read after
the literal actual nested current ratio dispatcher.
All true extra/guard/base metadata must satisfy the
displayed original physical equality receipts; not
silently discarded or padded afterward. -/
theorem actualOldRatioOriginalEndpointGraphRead432
    (extra extra':Packet)(a b:RatioLabel Col Act)
    (hKey:actualOldRatioPhysicalChainKey432 w.loc a=actualOldRatioPhysicalChainKey432 w.loc b)
    (hRaw:extra.raw=extra'.raw)(hHeld:extra.held=extra'.held)
    (hCol:extra.columns.image Prod.fst=extra'.columns.image Prod.fst)
    (hZ:extra.z.image (fun i=>(w.loc i).1)=extra'.z.image (fun i=>(w.loc i).1))
    (hSite:extra.siteTags=extra'.siteTags)(hBond:extra.bondTags=extra'.bondTags)
    (D:ActualOrdinaryDecoratedRead N.val M.val):
    let Q:=actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra a
    let Q':=actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra' b
    actualOldRatioPacketDecorate432 w Q D=
      actualOldRatioPacketDecorate432 w Q' D :=by
  intro Q Q'
  have hEnd:((ratioEndpoints a).toFinset.image (fun i=>(w.loc i).1))=
      ((ratioEndpoints b).toFinset.image (fun i=>(w.loc i).1)):=by
    simpa [List.toFinset_map] using congrArg List.toFinset
      (actualOldRatioPhysicalChainEndpointReads432 T R sites r tree a b hKey)
  obtain ⟨hr,hh,hc,hz,hs,hb⟩:=actualOldRatioNestedCompletePacketColorBlind432
    T R sites r tree cutC w tc rsel extra extra' a b hKey
    hRaw hHeld hCol hZ hSite hBond hEnd
  exact actualOldRatioPacketDecorateColorBlind432 w Q Q' D
    (actualOldRatioNativeWindowColorBlind432 T R sites r tree) hr hh hc hz hs hb

end
end Step17Source.Occupied.Marked
