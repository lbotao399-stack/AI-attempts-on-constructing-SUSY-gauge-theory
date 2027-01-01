import B7ActualOldRegisteredOffsetRouteRadius432
import B7ActualOldAffineFProjectedRadiusFromOffsetFrozen432

/-! Actual LRead copied-field projection radius. Fine
transport labels contribute all route links, not only
curvature face potential; use the same physical signed
midpoint isometry on the full true reference read. Noise
uses the complete already proved actual DQ read packet.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeH2OwnerJoin851
  XuGap.ActualNativeOwnerFineCount851 XuGap.ActualRepairMarkComponents851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (R:ℕ)
local notation "Col"=>ActualOldFineCol432 N.val
local notation "Row"=>ActualOldAllChannelInputRow432 N M
local notation "a" e=>nativeCenteredParent (m:=M.val) step.L e.1
local notation "pot" u=>actualOldAffinePotentialPhysical432 T R u
local notation "B"=>actualOldAffinePotentialDiameterBound432 (step:=step) R
local notation "D"=>((B+1)/2)/step.L+1
local notation "P"=>actualA0NativeStationaryPatchRadius432 step
variable (hLift:∀(h:ActualFirstSignedChannel432)(x:I)(i:Fin 4),
    |(T.sites h).lift x i|≤(P:ℤ))

theorem actualOldSameLevelPossibleBaseRadius432(x y:Site N.val)
    (h:actualOldSameLevelPossible432 R x y):
    nativeSupDist (toNativeSite x) (toNativeSite y)≤R:=by
  obtain ⟨u,hcut,hend⟩:=h
  rw [←hend]
  exact (actualOldNativeEndRouteRadius432 x _).trans hcut

theorem actualOldRegisteredFaceBaseRadius432 (f:RegisteredFace N.val)(e:Link N.val)
    (h:e∈actualOldRegisteredFaceReads432 f):
    nativeSupDist (toNativeSite f.1) (toNativeSite e.1)≤2:=
  (faceBondEndpoints f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) e
    (show e∈faceBonds f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) from h)).1

/-- Both L read physical copied endpoints are local to actual
q, including the possible raw path transporter in fine rows.
All color slots are irrelevant to geometric radius only. -/
theorem actualOldAffineLReadCopiedMidpointRadius432(u:Row)(q:Col)(hq:q.1∈pot u)
    (e:Link N.val)(he:e∈(actualOldAffineLRead432 T R u q).copied):
    nativeSupDist (actualOldOrdinaryMidpoint432 N q.1) (actualOldOrdinaryMidpoint432 N e)≤B:=by
  classical
  unfold actualOldAffineLRead432 at he
  rw [if_pos hq] at he
  rcases Finset.mem_union.mp he with he|he
  · have h:e=q.1:=Finset.mem_singleton.mp he
    subst e;simp [nativeSupSelf]
  rcases u with ⟨h,u⟩
  cases u with
  | inr b=>
    have h0:=actualOldNoisePotentialPhysicalDiameter432 T hLift h b.1 q.1 e hq he
    exact h0.trans (le_max_right _ _)
  | inl p=>
    obtain ⟨q0,hq0,hqmap⟩:=Finset.mem_image.mp hq
    have hqrad:=actualOldFinePotentialReferenceBaseRadius432 R p.1 q0 hq0
    have hsrc:∃e0:Link N.val,
        actualOldOrdinarySignedNativeStored432 cutF h e0=e ∧
        nativeSupDist (toNativeSite p.1.1) (toNativeSite e0.1)≤R+4:=by
      split at he
      · obtain ⟨e0,he0,hm⟩:=Finset.mem_image.mp he
        exact ⟨e0,hm,(actualOldRegisteredFaceBaseRadius432 p.1 e0 he0).trans (by omega)⟩
      · obtain ⟨f,hf,he⟩:=Finset.mem_biUnion.mp he
        have hp:actualOldSameLevelPossible432 R p.1.1 f.1:=(Finset.mem_filter.mp hf).2.1
        obtain ⟨e0,he0,hm⟩:=Finset.mem_image.mp he
        refine ⟨e0,hm,?_⟩
        rcases Finset.mem_union.mp he0 with he0|he0
        · exact (actualOldSameLevelEntryReadRadius432 R p.1.1 f.1 e0 he0).1.trans (by omega)
        · exact (nativeSupTriangle (toNativeSite p.1.1) (toNativeSite f.1) (toNativeSite e0.1)).trans
            ((Nat.add_le_add (actualOldSameLevelPossibleBaseRadius432 R p.1.1 f.1 hp)
              (actualOldRegisteredFaceBaseRadius432 f e0 he0)).trans (by omega))
    obtain ⟨e0,hm,herad⟩:=hsrc
    rw [←hqmap,←hm,actualOldSignedPhysicalMidpointDist432]
    have ht:=nativeSupTriangle (toNativeSite q0.1) (toNativeSite p.1.1) (toNativeSite e0.1)
    rw [nativeSupSymm (toNativeSite q0.1) (toNativeSite p.1.1)] at ht
    have hb:nativeSupDist (toNativeSite q0.1) (toNativeSite e0.1)≤2*(R+4):=by omega
    exact ((actualOldMidpointRadiusFromBase432 q0 e0 _ hb).trans (by omega)).trans (le_max_left _ _)

theorem actualOldAffineLReadProjectedRadius432(u:Row)(q:Col)(hq:q.1∈pot u)
    (x:NativeSite M.val)(hx:x∈actualOldAffineProjectedPacket432 T
      (actualOldAffineLRead432 T R u q)):
    nativeSupDist (a q.1) x≤D+2:=by
  classical
  have hx':x∈(actualOldPhysicalLinkEndpoints432 (actualOldAffineLRead432 T R u q).copied).image
    (nativeCenteredParent (m:=M.val) step.L):=by
    simpa [actualOldAffineProjectedPacket432,actualOldAffineLRead432,hq,
      actualOldAffineQbarCopiedReads432] using hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx'
  obtain ⟨e,he,hy⟩:=Finset.mem_biUnion.mp hy
  have hd:=actualOldMidpointToProjectedParentRadius432 step.L B step.hL hNM q.1 e
    (actualOldAffineLReadCopiedMidpointRadius432 T R hLift u q hq e he)
  rcases Finset.mem_insert.mp hy with h|h
  · subst y;exact hd.trans (by omega)
  · have h':y=advance e.1 e.2:=Finset.mem_singleton.mp h
    subst y
    have hEnd: nativeSupDist (a e) (nativeCenteredParent (m:=M.val) step.L (advance e.1 e.2))≤2:=
      (actualOldCenteredParentDist432 step.L 1 step.hL hNM e.1 _ (storedStepDist e.1 e.2)).trans (by
        have h:=Nat.div_le_self 1 step.L;omega)
    exact (nativeSupTriangle (a q.1) (a e) _).trans (Nat.add_le_add hd hEnd)
end
end Step17Source.Occupied.Marked
