import B7ActualOldOffsetReferenceProjectedPacket432
import B7ActualOldSelectorPotentialPhysicalRadius432

/-! Literal actual reference EAll and carry geometry, full
same-level bounded route and all actually possible selector
tests. Projection is geometric only, no copied/raw numerical
equation. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualRepairMarkComponents851
  XuGap.ActualRepairMarkHaloLocality851 XuGap.ActualSixPhysicalRows851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldReferenceSameLevelFacePacketRadius432(R:ℕ)(p q:RegisteredFace n)
    (hq:actualOldSameLevelPossible432 R p.1 q.1)(e:Link n)
    (he:e∈actualOldSameLevelEntryReads432 R p.1 q.1∪actualOldRegisteredFaceReads432 q):
    nativeSupDist (toNativeSite p.1) (toNativeSite e.1)≤R+2 ∧
    nativeSupDist (toNativeSite p.1) (toNativeSite (advance e.1 e.2))≤R+2:=by
  rcases Finset.mem_union.mp he with h|h
  · have ht:=actualOldSameLevelEntryReadRadius432 R p.1 q.1 e h
    exact ⟨ht.1.trans (by omega),ht.2.trans (by omega)⟩
  · obtain ⟨u,hcut,hend⟩:=hq
    have h1:nativeSupDist (toNativeSite p.1) (toNativeSite q.1)≤R:=by
      rw [←hend];exact (actualOldNativeEndRouteRadius432 p.1 _).trans hcut
    have h2:=faceBondEndpoints q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1) e
      (show e∈faceBonds q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1) from h)
    exact ⟨(nativeSupTriangle (toNativeSite p.1) (toNativeSite q.1) _).trans (Nat.add_le_add h1 h2.1),
      (nativeSupTriangle (toNativeSite p.1) (toNativeSite q.1) _).trans (Nat.add_le_add h1 h2.2)⟩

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

theorem actualOldReferenceFineEPacketRadius432(R:ℕ)(p:FC F)(z:NativeSite M.val)
    (hz:z∈proj (actualOldFineERead432 (m:=M.val) R p)):
    nativeSupDist (par p.1.1) z≤(R+2)/step.L+1:=by
  classical
  unfold actualOldFineERead432 at hz
  split at hz
  · apply actualOldReferenceFineEndpointProjectionRadius432 step hNM p.1.1 _ (R+2) _ z
    · intro e he
      have h:=faceBondEndpoints p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1) e
        (show e∈faceBonds p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1) from he)
      exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩
    · simpa [actualOldRawFacePacket432,actualOldRawReferencePacketProjected432] using hz
  · rw [actualOldRawReferencePacketProjectedBiUnion432] at hz
    obtain ⟨q,hq,hz⟩:=Finset.mem_biUnion.mp hz
    apply actualOldReferenceFineEndpointProjectionRadius432 step hNM p.1.1 _ (R+2) _ z
    · intro e he
      exact actualOldReferenceSameLevelFacePacketRadius432 R p.1 q (Finset.mem_filter.mp hq).2 e he
    · simpa [actualOldRawReferencePacketProjected432] using hz

theorem actualOldReferenceCoarseEPacketRadius432(Rout:ℕ)(p:CC C)(z:NativeSite M.val)
    (hz:z∈proj (actualOldCoarseERead432 (n:=N.val) Rout p)):
    nativeSupDist (toNativeSite p.1.1) z≤Rout+2:=by
  classical
  unfold actualOldCoarseERead432 at hz
  split at hz
  · apply actualOldReferenceCoarseEndpointProjectionRadius432 p.1.1 _ (Rout+2) _ z
    · intro e he
      have h:=faceBondEndpoints p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1) e
        (show e∈faceBonds p.1.1 (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1) from he)
      exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩
    · simpa [actualOldCoarseFacePacket432,actualOldRawReferencePacketProjected432] using hz
  · rw [actualOldRawReferencePacketProjectedBiUnion432] at hz
    obtain ⟨q,hq,hz⟩:=Finset.mem_biUnion.mp hz
    apply actualOldReferenceCoarseEndpointProjectionRadius432 p.1.1 _ (Rout+2) _ z
    · intro e he
      exact actualOldReferenceSameLevelFacePacketRadius432 Rout p.1 q (Finset.mem_filter.mp hq).2 e he
    · simpa [actualOldRawReferencePacketProjected432] using hz

theorem actualOldReferenceNoiseEPacketRadius432(b:B)(z:NativeSite M.val)
    (hz:z∈proj (actualOldNoisePacket432 (n:=N.val) b)):
    nativeSupDist (toNativeSite b.1) z≤1:=by
  apply actualOldReferenceCoarseEndpointProjectionRadius432 b.1 {b} 1 _ z
  · intro e he
    have he':e=b:=Finset.mem_singleton.mp he
    subst e
    exact ⟨by simp [nativeSupSelf],storedStepDist b.1 b.2⟩
  · simpa [actualOldNoisePacket432,actualOldRawReferencePacketProjected432] using hz

theorem actualOldReferenceCarryPacketRadius432(Rout b:ℕ)(tc rsel:ℝ)
    (ht:0<tc)(hrsel:0<rsel)(hb:rsel*Real.log (2/tc)≤(b:ℝ))
    (q:CC C)(z:NativeSite M.val)
    (hz:z∈proj (actualOldCarryRead432 (n:=N.val) Rout tc rsel q)):
    nativeSupDist (toNativeSite q.1.1) z≤max Rout b+2:=by
  unfold actualOldCarryRead432 at hz
  rw [actualOldRawReferencePacketProjectedUnion432] at hz
  rcases Finset.mem_union.mp hz with hz|hz
  · exact (actualOldReferenceCoarseEPacketRadius432 step Rout q z hz).trans
      (Nat.add_le_add_right (le_max_left _ _) _)
  · split at hz
    · apply actualOldReferenceCoarseEndpointProjectionRadius432 q.1.1 _ (max Rout b+2) _ z
      · intro e he
        have h:=faceBondEndpoints q.1.1 (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) e
          (show e∈faceBonds q.1.1 (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1) from he)
        exact ⟨h.1.trans (by omega),h.2.trans (by omega)⟩
      · simpa [actualOldCoarseFacePacket432,actualOldRawReferencePacketProjected432] using hz
    · apply actualOldReferenceCoarseEndpointProjectionRadius432 q.1.1 _ (max Rout b+2) _ z
      · intro e he
        have hh:=actualOldSelectorTestReadRadius432 tc rsel ht hrsel b hb q.1 e he
        exact ⟨hh.1.trans (Nat.add_le_add_right (le_max_right _ _) _),
          hh.2.trans (Nat.add_le_add_right (le_max_right _ _) _)⟩
      · simpa [actualOldRawReferencePacketProjected432] using hz

end
end Step17Source.Occupied.Marked
