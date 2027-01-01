import ActualOldRatioRHSNestedGraphColorBlind432

/-! Direct exact full original ratio physical-word fiber
to same actual ordinary RHS decorated record: nested native
current row/window packet first, then original complete
RHS raw/held/tree/repair and xi support. Other original
fixed base/global metadata is common by genuine source receipt.
No off-label graph equality. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualOrdinaryProjectedComponentWindow851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851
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
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))
variable (RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (F:ActualAuxiliaryForestPaths N.val)
variable (xiF:Link N.val→Finset(NativeSite N.val))(xiC:Link M.val→Finset(NativeSite M.val))
variable (globalReads:List Read)(globalRaw:Finset(Link N.val))(globalHeld:Finset(Link M.val))
variable (priorSupport:Finset(NativeSite M.val))(base:ActualOrdinaryDecoratedRead N.val M.val)

theorem actualOldRatioOriginalFullRHSGraphRead432
    (extra extra':Packet)(a b:RatioLabel Col Act)
    (hKey:actualOldRatioPhysicalChainKey432 w.loc a=actualOldRatioPhysicalChainKey432 w.loc b)
    (hRaw:extra.raw=extra'.raw)(hHeld:extra.held=extra'.held)
    (hCol:extra.columns.image Prod.fst=extra'.columns.image Prod.fst)
    (hZ:extra.z.image (fun i=>(w.loc i).1)=extra'.z.image (fun i=>(w.loc i).1))
    (hSite:extra.siteTags=extra'.siteTags)(hBond:extra.bondTags=extra'.bondTags):
    let Q:=actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra a
    let Q':=actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra' b
    actualOldRatioRHSCompleteDecorated432 w RF RC F step.L xiF xiC globalReads globalRaw globalHeld priorSupport base Q=
      actualOldRatioRHSCompleteDecorated432 w RF RC F step.L xiF xiC globalReads globalRaw globalHeld priorSupport base Q':=by
  intro Q Q'
  have hEnd:((ratioEndpoints a).toFinset.image (fun i=>(w.loc i).1))=
      ((ratioEndpoints b).toFinset.image (fun i=>(w.loc i).1)):=by
    simpa [List.toFinset_map] using congrArg List.toFinset
      (actualOldRatioPhysicalChainEndpointReads432 T R sites r tree a b hKey)
  obtain ⟨hr,hh,hc,hz,hs,hb⟩:=actualOldRatioNestedCompletePacketColorBlind432
    T R sites r tree cutC w tc rsel extra extra' a b hKey
    hRaw hHeld hCol hZ hSite hBond hEnd
  exact actualOldRatioRHSCompleteDecoratedColorBlind432 w RF RC F step.L xiF xiC
    globalReads globalRaw globalHeld priorSupport base Q Q'
    (actualOldRatioNativeWindowColorBlind432 T R sites r tree) hr hh hc hz hs hb

end
end Step17Source.Occupied.Marked
