import B7ActualOldAffineLReadActualProjectedRadius432

/-! Original raw row-reference projection BEFORE the true signed
channel change. This is only geometry, not raw/copy numerical
identification. The copied Qbar complete physical connector is
expanded separately after physical predictor keys are transformed.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "Row"=>InputRow F B
local notation "RP"=>ActualOldRawEnergyReadPacket432 N.val M.val
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
local notation "par"=>nativeCenteredParent (m:=M.val) step.L

def actualOldInputReferenceAnchor432(a:Row):NativeSite M.val:=
  match a with
  | .inl p=>par p.1.1
  | .inr b=>toNativeSite b.1.1

def actualOldRawReferencePacketProjected432(P:RP):Finset (NativeSite M.val):=
  ((actualOldPhysicalLinkEndpoints432 (P.raw∪P.copied)).image par)∪
    ((actualOldPhysicalLinkEndpoints432 (P.coarse∪P.predictor)).image toNativeSite)

theorem actualOldRawReferencePacketProjectedUnion432(A B:RP):
    actualOldRawReferencePacketProjected432 step (actualOldReadUnion432 A B)=
      actualOldRawReferencePacketProjected432 step A∪actualOldRawReferencePacketProjected432 step B:=by
  classical
  ext x
  simp [actualOldRawReferencePacketProjected432,actualOldReadUnion432,
    actualOldPhysicalLinkEndpoints432,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image] <;> aesop

theorem actualOldRawReferencePacketProjectedBiUnion432{K:Type}
    (S:Finset K)(P:K→RP):
    actualOldRawReferencePacketProjected432 step (actualOldReadBiUnion432 S P)=
      S.biUnion (fun k=>actualOldRawReferencePacketProjected432 step (P k)):=by
  classical
  ext x
  simp [actualOldRawReferencePacketProjected432,actualOldReadBiUnion432,
    actualOldPhysicalLinkEndpoints432,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image] <;> aesop

theorem actualOldReferenceFineEndpointProjectionRadius432(x:Site N.val)
    (S:Finset (Link N.val))(D:ℕ)
    (h:∀e∈S,nativeSupDist (toNativeSite x) (toNativeSite e.1)≤D∧
      nativeSupDist (toNativeSite x) (toNativeSite (advance e.1 e.2))≤D)
    (z:NativeSite M.val)(hz:z∈(actualOldPhysicalLinkEndpoints432 S).image par):
    nativeSupDist (par x) z≤D/step.L+1:=by
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨e,he,hy⟩:=Finset.mem_biUnion.mp hy
  rcases Finset.mem_insert.mp hy with heq|heq
  · subst y
    exact actualOldCenteredParentDist432 step.L D step.hL hNM x e.1 (h e he).1
  · have h'=Finset.mem_singleton.mp heq
    subst y
    exact actualOldCenteredParentDist432 step.L D step.hL hNM x (advance e.1 e.2) (h e he).2

theorem actualOldReferenceCoarseEndpointProjectionRadius432(x:Site M.val)
    (S:Finset (Link M.val))(D:ℕ)
    (h:∀e∈S,nativeSupDist (toNativeSite x) (toNativeSite e.1)≤D∧
      nativeSupDist (toNativeSite x) (toNativeSite (advance e.1 e.2))≤D)
    (z:NativeSite M.val)(hz:z∈(actualOldPhysicalLinkEndpoints432 S).image toNativeSite):
    nativeSupDist (toNativeSite x) z≤D:=by
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨e,he,hy⟩:=Finset.mem_biUnion.mp hy
  rcases Finset.mem_insert.mp hy with heq|heq
  · subst y;exact (h e he).1
  · have h'=Finset.mem_singleton.mp heq
    subst y;exact (h e he).2

end
end Step17Source.Occupied.Marked
