import ActualBufferedBand432
import ActualPortTargetRawPastGeometry432
import ActualPortDoubledNativeNode432
/-! Actual physical both-plane buffer on the negative half:
the gauge plane is N in the doubled torus (opposite to zero),
with at least two gauge steps of room. This excludes the matter
row whose centered representative is +N/2, even though its odd
node lies just beyond the gauge seam. No hidden equality of
raw one-grid and doubled target sites. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Tulip YM.CF.Buffered Matrix Finset
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}{w:ℕ}

theorem actualPortBufferedPastBandNegative432(hw:2≤w)(x:Site (More N))
    (hx:x∈band N 3 (N.val:ℤ) w):
    N.val+2≤(x 3).val∧(x 3).val+2≤2*N.val:=by
  obtain ⟨h₁,h₂⟩:=
    (band_spec 3 (N.val:ℤ) w x).mp hx
  let y:(ZMod (More N).val):=x 3-(N.val:ℤ)
  let r:=y.val
  change w≤r at h₁
  change r+w≤N.val at h₂
  have hr:(r+N.val)<(More N).val:=by
    change r+N.val<N.val*2
    omega
  have hxy:x 3=((r+N.val:ℕ):ZMod (More N).val):=by
    rw [Nat.cast_add,show (r:ZMod (More N).val)=y from ZMod.natCast_zmod_val _]
    change x 3=(x 3-((N.val:ℤ):ZMod (More N).val))+(N.val:ZMod (More N).val)
    rw [Int.cast_natCast,sub_add_cancel]
  rw [hxy,ZMod.val_natCast_of_lt hr]
  omega

theorem actualPortBufferedPastBandLink432(hw:2≤w)(e:Edge (Site (More N)))
    (he:e.1∈band N 3 (N.val:ℤ) w):actualPortTargetPastLink432 (N:=N) e:=by
  obtain ⟨h₁,h₂⟩:=actualPortBufferedPastBandNegative432 hw _ he
  have ht:(e.1 3).valMinAbs<0:=by
    by_contra! h
    have h' := (e.1 3).valMinAbs_nonneg_iff.mp h
    change (e.1 3).val≤(N.val*2)/2 at h'
    omega
  unfold actualPortTargetPastLink432
  split
  · exact Or.inl ht
  · exact Or.inl ht.le

theorem actualPortBufferedPastBandMode432(hw:2≤w)(i:Single N)
    (hi:i∈modesIn N (band N 3 (N.val:ℤ) w)):
    (i.1.1 3).valMinAbs<0:=by
  rw [modes_at] at hi
  obtain ⟨h₁,h₂⟩:=actualPortBufferedPastBandNegative432 hw _ hi
  have hv:((node i.1.1) 3).val=2*(i.1.1 3).val+1:=by
    rw [show node i.1.1=actualPortTargetNode432 i.1.1 from actualPortDoubledNativeNode432 _]
    unfold actualPortTargetNode432
    rw [ZMod.val_natCast_of_lt]
    have hp:=ZMod.val_lt (i.1.1 3)
    change 2*(i.1.1 3).val+1<N.val*2
    omega
  rw [hv] at h₁
  by_contra! h
  have h':=(i.1.1 3).valMinAbs_nonneg_iff.mp h
  omega
end
end Paper
#print axioms Paper.actualPortBufferedPastBandNegative432
#print axioms Paper.actualPortBufferedPastBandLink432
#print axioms Paper.actualPortBufferedPastBandMode432
