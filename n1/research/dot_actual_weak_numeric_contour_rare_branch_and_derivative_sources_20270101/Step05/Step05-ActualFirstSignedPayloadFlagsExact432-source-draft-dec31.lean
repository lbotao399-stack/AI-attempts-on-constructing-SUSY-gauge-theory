import Step05ActualFirstSignedTypedSeedCountLocalPayload432
import Step05ActualFirstSignedFlagIncidenceOwn432
import ActualOldLocalChosenAnchorClosure432

/-! The actual local signed payload's flag part is exactly the
physical Bad sites in the actual H2 energy component. Identity on
flags; actual chosen Bad singleton incident geometry. This binds the
local chosen count to the SAME G used by actual local flag cover. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOwnerEnergyBinding851
  XuGap.ActualAnchoredInnerChosenCount851 XuGap.NativeSchwartz
noncomputable section
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => NativeSite M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset Y)
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent Sites r)
theorem actualFirstSignedPayloadFlagsExact432(hr:0≤r)(ef:Equiv.Perm RF)(eb:Equiv.Perm RB):
    (actualPhysicalChannelPayload432 Sf Sn Bad Sites r A ef eb).toRight.toRight=
      actualFirstInnerFlagSites432 N M L cutF cutN X Sf Sn Bad r A:=by
  classical
  ext x
  constructor
  · intro hx
    have hh:Sum.inr(Sum.inr x)∈actualPhysicalChannelPayload432 Sf Sn Bad Sites r A ef eb:=by
      simpa using hx
    obtain ⟨l,hl,he⟩:=Finset.mem_map.mp hh
    have hL:l=Sum.inr(Sum.inr x):=by
      apply (actualPhysicalChannelPayloadEquiv432 ef eb).injective
      exact he.trans (by simp [actualPhysicalChannelPayloadEquiv432])
    subst l
    obtain ⟨s,hs,hsv⟩:=Finset.mem_map.mp hl
    change s.val=Sum.inr(Sum.inr x) at hsv
    have hBad:x∈Bad:=by have hp:=s.property;simpa [actualChosenSeeds,hsv] using hp
    have hsite:x∈Sites s:=by simp [firstGeneratedSeedSites,hsv]
    have hOwn:actualInnerMask Sites r A x=true:=
      (actualInnerMaskMem Sites r A x).mpr ⟨s,(Finset.mem_filter.mp hs).2,x,hsite,
      by rw [dist_self];positivity⟩
    exact Finset.mem_filter.mpr ⟨hBad,hOwn⟩
  · intro hx
    obtain ⟨hb,hxA⟩:=Finset.mem_filter.mp hx
    let s:actualChosenSeeds Sf Sn Bad:=⟨Sum.inr(Sum.inr x),by simp [actualChosenSeeds,hb]⟩
    have hsite:x∈Sites s:=by simp [firstGeneratedSeedSites,s]
    have hOwner:actualInnerOwner Sites r s=A:=
      actualOldChosenAnchorNearInner432 Sites r A hr x x s hxA hsite
        (by rw [dist_self];positivity)
    have hs:s∈actualInnerSeeds Sites r A:=by simp [actualInnerSeeds,hOwner]
    have hl:Sum.inr(Sum.inr x)∈payload Sf Sn Bad Sites r A:=
      Finset.mem_map.mpr ⟨s,hs,rfl⟩
    have he:Sum.inr(Sum.inr x)∈actualPhysicalChannelPayload432 Sf Sn Bad Sites r A ef eb:=
      Finset.mem_map.mpr ⟨_,hl,by simp [actualPhysicalChannelPayloadEquiv432]⟩
    simpa using he
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedPayloadFlagsExact432
