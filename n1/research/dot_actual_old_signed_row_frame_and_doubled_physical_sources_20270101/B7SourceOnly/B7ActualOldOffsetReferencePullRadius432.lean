import B7ActualOldOffsetReferenceECarryRadius432

/-! Actual original nested EAll plus M·Carry copied offset
read radius BEFORE physical signed transform. Every structural
M candidate, including zero and diagonal, is retained. True
mixed Lz−r and same-level route under the actual cut.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualRepairMarkComponents851
  XuGap.ActualRepairMarkHaloLocality851 XuGap.ActualSixPhysicalRows851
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
local notation "proj"=>actualOldRawReferencePacketProjected432 step
local notation "a" u=>actualOldInputReferenceAnchor432 step u

theorem actualOldReferenceMAnchorRadius432(R:ℕ)(u:Row)(q:CC C)
    (h:actualOldMStructural432 step R u q):
    nativeSupDist (a u) (toNativeSite q.1.1)≤R/step.L+1:=by
  cases u with
  | inl p=>
    have hh:=actualOldMixedPossibleParentRadius432 step R p.1.1 q.1.1 h
    have hdiv:nativeSupDist (par p.1.1) (toNativeSite q.1.1)≤(R+step.L)/step.L:=
      (Nat.le_div_iff_mul_le step.hL).mpr (by simpa [Nat.mul_comm] using hh)
    have hd:(R+step.L)/step.L=R/step.L+1:=by omega
    exact hdiv.trans_eq hd
  | inr b=>
    obtain ⟨u,hcut,hend⟩:=h
    change nativeSupDist (toNativeSite b.1.1) (toNativeSite q.1.1)≤_
    rw [←hend]
    exact ((actualOldNativeEndRouteRadius432 b.1.1 _).trans hcut).trans (by omega)

theorem actualOldReferenceMReadRadius432(R:ℕ)(u:Row)(q:CC C)(z:NativeSite M.val)
    (hz:z∈proj (actualOldMRead432 step R u q)):
    nativeSupDist (a u) z≤R/step.L+1:=by
  cases u with
  | inl p=>
    apply actualOldReferenceFineEndpointProjectionRadius432 step hNM p.1.1 _ R _ z
    · intro e he
      exact actualOldMixedEntryReadRadius432 step R p.1.1 q.1.1 e he
    · simpa [actualOldMRead432,actualOldRawReferencePacketProjected432] using hz
  | inr b=>
    apply actualOldReferenceCoarseEndpointProjectionRadius432 b.1.1 _ (R/step.L+1) _ z
    · intro e he
      have hh:=actualOldSameLevelEntryReadRadius432 (R/step.L) b.1.1 q.1.1 e he
      exact ⟨hh.1.trans (by omega),hh.2.trans (by omega)⟩
    · simpa [actualOldMRead432,actualOldRawReferencePacketProjected432] using hz

theorem actualOldReferencePullReadRadius432(R b:ℕ)(tc rsel:ℝ)
    (ht:0<tc)(hrsel:0<rsel)(hb:rsel*Real.log (2/tc)≤(b:ℝ))
    (u:Row)(z:NativeSite M.val)(hz:z∈proj (actualOldPullRead432 step R tc rsel u)):
    nativeSupDist (a u) z≤R/step.L+1+(max (R/step.L) b+2):=by
  classical
  unfold actualOldPullRead432 at hz
  rw [actualOldRawReferencePacketProjectedBiUnion432] at hz
  obtain ⟨q,hq,hz⟩:=Finset.mem_biUnion.mp hz
  rw [actualOldRawReferencePacketProjectedUnion432] at hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact (actualOldReferenceMReadRadius432 step hNM R u q z hz).trans (by omega)
  · have h1:=actualOldReferenceMAnchorRadius432 step R u q (Finset.mem_filter.mp hq).2
    have h2:=actualOldReferenceCarryPacketRadius432 step (R/step.L) b tc rsel ht hrsel hb q z hz
    exact (nativeSupTriangle (a u) (toNativeSite q.1.1) z).trans (Nat.add_le_add h1 h2)

theorem actualOldReferenceEAllReadRadius432(R:ℕ)(u:Row)(z:NativeSite M.val)
    (hz:z∈proj (actualOldEAllRead432 R u)):
    nativeSupDist (a u) z≤(R+2)/step.L+1:=by
  cases u with
  | inl p=>exact actualOldReferenceFineEPacketRadius432 step hNM R p z hz
  | inr b=>exact (actualOldReferenceNoiseEPacketRadius432 step b.1 z hz).trans (by omega)

theorem actualOldReferenceCopiedOffsetReadRadius432(R b:ℕ)(tc rsel:ℝ)
    (ht:0<tc)(hrsel:0<rsel)(hb:rsel*Real.log (2/tc)≤(b:ℝ))
    (u:Row)(z:NativeSite M.val)(hz:z∈proj
      (actualOldReadUnion432 (actualOldEAllRead432 R u) (actualOldPullRead432 step R tc rsel u))):
    nativeSupDist (a u) z≤max ((R+2)/step.L+1) (R/step.L+1+(max (R/step.L) b+2)):=by
  rw [actualOldRawReferencePacketProjectedUnion432] at hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact (actualOldReferenceEAllReadRadius432 step hNM R u z hz).trans (le_max_left _ _)
  · exact (actualOldReferencePullReadRadius432 step hNM R b tc rsel ht hrsel hb u z hz).trans (le_max_right _ _)
end
end Step17Source.Occupied.Marked
