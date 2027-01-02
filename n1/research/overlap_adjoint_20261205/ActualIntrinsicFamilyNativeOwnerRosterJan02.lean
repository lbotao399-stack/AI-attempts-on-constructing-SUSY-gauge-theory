import ActualIntrinsicFamilyOwnerReassemblyJan02
import B7ActualOldGammaFullOwnerRoster432

/-! The raw owner roster is the physical encoding of the original
full global mandatory Bset, not an independently selected tally. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCorrectedOwnerBoundaryReplayJan02
open XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
variable (Xseed:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L b:ℕ)(A:Finset RawSeed)
local notation "sites"=>actualCorrectedPossibleSeedSitesJan02 Xseed L (id:Y→Y)
local notation "psites"=>fun s:↥A=>sites s.val
local notation "adj"=>actualPotentialFullOwnerAdjJan02 sites (b:ℝ)
local notation "Owner"=>originalFullSeedComponent851 psites (b:ℝ)
local instance : DecidableEq Owner:=Classical.decEq _
local notation "raw"=>actualIntrinsicFullOwnerFiberRawJan02 Xseed L b A

/-- Exact original Bset image under the full seed-fiber label.
It is precisely the induced raw owner roster of the same selected
physical primary sector. -/
theorem actualIntrinsicNativeBsetRawRosterJan02:
    (actualOldGlobalFullOwnerRoster432 psites (b:ℝ)).image raw=
      (Finset.univ:Finset ↥A).image (fun s=>actualOwnerRawKeysJan02 adj A s.val):=by
  classical
  unfold actualOldGlobalFullOwnerRoster432
  rw [Finset.image_image]
  apply Finset.image_congr
  intro s _
  exact actualIntrinsicFullOwnerFiberRawExactJan02 Xseed L b A s

/-- No two original mandatory B keys have the same nonempty
physical raw owner label. Thus decoding a raw owner in the
reassembled exact roster gives a genuinely unique original key. -/
theorem actualIntrinsicNativeBsetRawInjectiveJan02(o p:Owner)
    (ho:o∈actualOldGlobalFullOwnerRoster432 psites (b:ℝ))
    (he:raw o=raw p):o=p:=by
  classical
  unfold actualOldGlobalFullOwnerRoster432 at ho
  obtain ⟨s,_,hs⟩:=Finset.mem_image.mp ho
  have hm:s.val∈raw o:=by
    unfold actualIntrinsicFullOwnerFiberRawJan02
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
  rw [he] at hm
  unfold actualIntrinsicFullOwnerFiberRawJan02 at hm
  obtain ⟨t,ht,hts⟩:=Finset.mem_image.mp hm
  have h:t=s:=Subtype.ext hts
  subst t
  exact hs.symm.trans (Finset.mem_filter.mp ht).2

end
end Step17Source.Occupied.Marked
