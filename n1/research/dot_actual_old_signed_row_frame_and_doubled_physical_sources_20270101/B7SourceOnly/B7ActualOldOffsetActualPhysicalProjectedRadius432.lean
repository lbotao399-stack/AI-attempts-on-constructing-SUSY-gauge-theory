import B7ActualOldQbarCompleteProjectedRadius432
import B7ActualOldOffsetReferencePullRadius432

/-! Actual physical signed copied offset projection, including
complete normalized copied Qbar expansion at every genuine
physical predictor key. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualSixPhysicalRows851
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (cutC:Paper.Lattice M)(hodd:2*((step.L-1)/2)=step.L-1)
variable (R:ℕ)(tc rsel:ℝ)
local notation "par"=>nativeCenteredParent (m:=M.val) step.L
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "Col"=>ActualOldFineCol432 N.val
local notation "AP"=>ActualOldAffineReadPacket432 N M
local notation "physF" h=>actualOldOrdinarySignedNativeStored432 cutF h
local notation "physC" h=>actualOldOrdinarySignedNativeStored432 cutC h
local notation "ref" u=>actualOldReadUnion432 (actualOldEAllRead432 R u.2)
    (actualOldPullRead432 step R tc rsel u.2)
local notation "off" u=>actualOldAffineOffsetRead432 (step:=step) (cutF:=cutF) cutC R tc rsel u
local notation "sA" u=>actualOldNativeSignedCoord432 u.1 (actualOldInputReferenceAnchor432 step u.2)
local notation "proj"=>actualOldAffineProjectedPacket432 T
local notation "rproj"=>actualOldRawReferencePacketProjected432 step
local notation "Qcap"=>(16*P+2*step.L+1)/step.L+1
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

theorem actualOldOffsetPhysicalProjectedDecomp432(u:Row):
    proj (off u)=
      ((rproj (ref u)).image (actualOldNativeSignedCoord432 u.1))∪
      ((actualOldPhysicalLinkEndpoints432 (actualOldAffineQbarCopiedReads432 T (off u))).image par):=by
  classical
  unfold actualOldAffineProjectedPacket432 actualOldRawReferencePacketProjected432
  simp only [actualOldAffineOffsetRead432,Finset.empty_union,Finset.union_empty,Finset.image_empty]
  rw [←Finset.image_union]
  simp only [actualOldPhysicalLinkEndpoints432,Finset.biUnion_union,Finset.image_union]
  rw [←actualOldPhysicalLinkEndpoints432,←actualOldPhysicalLinkEndpoints432]
  rw [actualOldSignedFineProjectedEndpoints432 cutF u.1 step.L step.hL hNM hodd cutC,
    actualOldSignedCoarseProjectedEndpoints432 cutC u.1]
  simp [actualOldPhysicalLinkEndpoints432,Finset.biUnion_union,Finset.image_union]
  ac_rfl

/-- A physical Qbar stored key in the original offset already
contributes both its coarse endpoints in the reference-projected
part; use its physical base, never the original signed row
coordinate again. -/
theorem actualOldOffsetPhysicalQbarBaseInReference432(u:Row)(b:Link M.val)
    (hb:b∈(off u).qbar):
    toNativeSite b.1∈(rproj (ref u)).image (actualOldNativeSignedCoord432 u.1):=by
  classical
  obtain ⟨b0,hb0,rfl⟩:=Finset.mem_image.mp hb
  have hp:b0∈(ref u).coarse∪(ref u).predictor:=Finset.mem_union_right _ hb0
  have hs:=actualOldPhysicalLinkEndpoint_mem432
    (((ref u).coarse∪(ref u).predictor).image (physC u.1)) (physC u.1 b0)
    (Finset.mem_image.mpr ⟨b0,hp,rfl⟩)
  have hh:toNativeSite (physC u.1 b0).1∈
      (actualOldPhysicalLinkEndpoints432 (((ref u).coarse∪(ref u).predictor).image (physC u.1))).image toNativeSite:=
    Finset.mem_image.mpr ⟨_,hs.1,rfl⟩
  rw [actualOldSignedCoarseProjectedEndpoints432 cutC u.1] at hh
  unfold actualOldRawReferencePacketProjected432
  rw [Finset.image_union]
  exact Finset.mem_union_right _ hh

theorem actualOldOffsetPhysicalAnchorRadius432(bsel:ℕ)(ht:0<tc)(hrsel:0<rsel)
    (hbsel:rsel*Real.log (2/tc)≤(bsel:ℝ))(u:Row)(z:NativeSite M.val)
    (hz:z∈proj (off u)):
    nativeSupDist (sA u) z≤
      max ((R+2)/step.L+1) (R/step.L+1+(max (R/step.L) bsel+2))+Qcap:=by
  let C:=max ((R+2)/step.L+1) (R/step.L+1+(max (R/step.L) bsel+2))
  have hRef:∀z∈(rproj (ref u)).image (actualOldNativeSignedCoord432 u.1),
      nativeSupDist (sA u) z≤C:=by
    intro z hz
    obtain ⟨z0,hz0,rfl⟩:=Finset.mem_image.mp hz
    rw [actualOldSignedNativeDistEq432]
    exact actualOldReferenceCopiedOffsetReadRadius432 step hNM R bsel tc rsel ht hrsel hbsel u.2 z0 hz0
  rw [actualOldOffsetPhysicalProjectedDecomp432 T cutC hodd R tc rsel u] at hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact (hRef z hz).trans (by omega)
  · obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨e,he,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨b,hb,he⟩:=Finset.mem_biUnion.mp he
    have hBase:=hRef (toNativeSite b.1)
      (actualOldOffsetPhysicalQbarBaseInReference432 T cutC R tc rsel u b hb)
    have hQ:=actualOldQbarCompleteProjectedRadius432 T cutC hodd hLift b (par x)
      (Finset.mem_image.mpr ⟨x,Finset.mem_biUnion.mpr ⟨e,he,hx⟩,rfl⟩)
    exact (nativeSupTriangle (sA u) (toNativeSite b.1) (par x)).trans
      (Nat.add_le_add hBase hQ)

end
end Step17Source.Occupied.Marked
