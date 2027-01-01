import ActualOldRatioOriginalEndpointGraphRead432

/-! True selected ratio vertex has nonempty physical projected
support independently of its numerical coefficient. Its first
actual active endpoint is explicitly in the original Used; the
literal own-window center reaches original windowReads and its
actual centered parent is in the complete projected support.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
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

def actualOldRatioFirstEndpoint432:RatioLabel Col J→J
  | .linear i=>i
  | .quadratic i _ _ _=>i

theorem actualOldRatioFirstEndpointMem432(a:RatioLabel Col J):
    actualOldRatioFirstEndpoint432 a∈ratioEndpoints a:=by
  cases a <;> simp [actualOldRatioFirstEndpoint432,ratioEndpoints]

theorem actualOldRatioNestedFirstEndpointMem432(extra:Packet)(a:RatioLabel Col J):
    actualOldRatioFirstEndpoint432 a∈
      (actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra a).z:=by
  classical
  unfold actualOldRatioNestedCompletePacket432
  rw [actualOldRatioFullPacketFoldEq432]
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact List.mem_toFinset.mpr (actualOldRatioFirstEndpointMem432 a)

theorem actualOldRatioPhysicalBlockNonempty432(extra:Packet)(a:RatioLabel Col J)
    (D:ActualOrdinaryDecoratedRead N.val M.val):
    (ordinaryOutputCompleteSupport step.L
      (actualOldRatioPacketDecorate432 w
        (actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra a) D)).Nonempty:=by
  classical
  let Q:=actualOldRatioNestedCompletePacket432 T R sites r tree cutC w tc rsel extra a
  let i:=actualOldRatioFirstEndpoint432 a
  have hz:i∈Q.z:=actualOldRatioNestedFirstEndpointMem432 T R sites r tree cutC w tc rsel extra a
  have hU:i∈actualOldComponentCoordinates432 w Q.raw Q.z:=by
    unfold actualOldComponentCoordinates432
    exact Finset.mem_union_right _ hz
  have hW:(w.loc i).1.1∈(actualOldRatioPacketDecorate432 w Q D).windowReads:=by
    unfold actualOldRatioPacketDecorate432
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w.loc i,
      Finset.mem_biUnion.mpr ⟨i,hU,w.center i⟩,rfl⟩)
  have hF:(w.loc i).1.1∈ordinaryFineCompleteSupport (actualOldRatioPacketDecorate432 w Q D):=by
    simp [ordinaryFineCompleteSupport,hW]
  exact ⟨_,ordinaryProjectedFineReadMem step.L _ _ hF⟩

end
end Step17Source.Occupied.Marked
