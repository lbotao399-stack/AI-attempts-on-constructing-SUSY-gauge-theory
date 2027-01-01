import B7ActualOldOffsetReferencePullRadius432
import ActualOldSignedNativeCenteredReplicaMove432

/-! Actual signed stored-link endpoint projection commutes with
the true centered parent and the same signed native coordinate.
Both endpoints survive reversal; no artificial lower-base shift.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)
local notation "A"=>actualOldSignedNativeOrientedStart432 cut h
local notation "read"=>actualOldOrdinarySignedNativeStored432 cut h

theorem actualOldSignedStoredEndpointSet432(e:Link N.val):
    ({(read e).1,advance (read e).1 (read e).2}:Finset (Site N.val))=
      ({e.1,advance e.1 e.2}:Finset (Site N.val)).image A:=by
  rcases e with ⟨x,i⟩
  have hs:=actualOldSignedNativeStepEnd432 cut h x (.inl i)
  rw [actualOldSignedNativePositiveStored432]
  by_cases hi:h.2 i
  · simp [hi,actualOldSignedPhysicalStep432,stepEnd] at hs ⊢
    rw [hs]
  · simp [hi,actualOldSignedPhysicalStep432,stepEnd] at hs ⊢
    rw [hs,advance_retreat]
    exact Finset.pair_comm _ _

theorem actualOldSignedPhysicalLinkEndpoints432(S:Finset (Link N.val)):
    actualOldPhysicalLinkEndpoints432 (S.image read)=
      (actualOldPhysicalLinkEndpoints432 S).image A:=by
  classical
  ext z
  simp only [actualOldPhysicalLinkEndpoints432,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hz⟩
    rw [actualOldSignedStoredEndpointSet432 cut h e] at hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact ⟨x,⟨e,he,hx⟩,rfl⟩
  · rintro ⟨x,⟨e,he,hx⟩,rfl⟩
    refine ⟨read e,⟨e,he,rfl⟩,?_⟩
    rw [actualOldSignedStoredEndpointSet432 cut h e]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

theorem actualOldSignedCoarseProjectedEndpoints432(S:Finset (Link N.val)):
    (actualOldPhysicalLinkEndpoints432 (S.image read)).image toNativeSite=
      ((actualOldPhysicalLinkEndpoints432 S).image toNativeSite).image
        (actualOldNativeSignedCoord432 h):=by
  rw [actualOldSignedPhysicalLinkEndpoints432,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact actualOldNativeSignedCoordRead432 cut h x

variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
variable (hodd:2*((L-1)/2)=L-1)(cutC:Paper.Lattice M)
local notation "par"=>nativeCenteredParent (m:=M.val) L

theorem actualOldSignedParentNativeEndpoint432(x:Site N.val):
    par (A x)=actualOldNativeSignedCoord432 h (par x):=by
  have hh:=actualOldSignedTreePhysicalParent432 L hL hNM hodd cut cutC h x
  have h0:toNativeSite (physicalParent (m:=M.val) L x)=par x:=by
    funext i;exact fromNativeSiteCoord _ i
  have h1:toNativeSite (physicalParent (m:=M.val) L (A x))=par (A x):=by
    funext i;exact fromNativeSiteCoord _ i
  have hp:=congrArg toNativeSite hh
  rw [h1,actualOldNativeSignedCoordRead432, h0] at hp
  exact hp

theorem actualOldSignedFineProjectedEndpoints432(S:Finset (Link N.val)):
    (actualOldPhysicalLinkEndpoints432 (S.image read)).image par=
      ((actualOldPhysicalLinkEndpoints432 S).image par).image
        (actualOldNativeSignedCoord432 h):=by
  rw [actualOldSignedPhysicalLinkEndpoints432,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact actualOldSignedParentNativeEndpoint432 cut h L hL hNM hodd cutC x

end
end Step17Source.Occupied.Marked
