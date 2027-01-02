import ActualIntrinsicSeedGeometryStaticJan02
import ActualIntrinsicSeedOwnerQueryJan02
import ActualIntrinsicLocalSeedCompletionJan02
import ActualCorrectedOwnerBoundaryReplayJan02

/-! Exact locally admitted owner and actual physical final
flag event for an immutable intrinsic leaf, across ALL
held Config. Only actual local query membership and
original fixed flag predicates; no global packing/legal
outside component witness. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOutputBadMagnitudeCoverage851
open XuGap.ActualCorrectedOwnerBoundaryReplayJan02
noncomputable section
variable {N M:ℕ+}{Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "P"=>S.template
local notation "C"=>P.common
local notation "Raw"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
local instance : DecidableEq Raw:=Classical.decEq _
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(r:ℝ)
variable (Q:Finset Raw)(owners:Finset (Finset Raw))(Xout Dout:Finset (NativeSite M.val))
local notation "q"=>actualIntrinsicSeedBitsFromOwnersJan02 Q (owners.biUnion id)
variable (V Qcopy V' Qcopy':Config M.val)
local notation "X" V Q=>actualExplicitCopiedInputQJan02 P V v cut Q actualFirstIdentityChannel432
local notation "Bad" V Q=>actualOutputBadSites (X V Q)
local notation "potential"=>actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V Qcopy
local notation "adj"=>actualPotentialFullOwnerAdjJan02 potential r

/-- Original actual complete H500 one-layer owner boundary
queries. Every requested seed and possible neighbor, whether
or not actually selected, is a real local source read. -/
def actualIntrinsicOwnerBoundaryAllJan02:Finset Raw:=
  owners.biUnion (actualOwnerBoundaryQueryJan02 adj)

def actualIntrinsicLocalOwnersPresentJan02(B:Finset (NativeSite M.val)):Prop:=
  ∀o∈owners,∃root∈o,
    actualIntrinsicOwnerPresenceJan02 adj (actualIntrinsicSeedCompletionJan02 q B) o root

def actualIntrinsicOwnerFlagPresentJan02(B:Finset (NativeSite M.val)):Prop:=
  actualIntrinsicBadPresenceJan02 q B ∧
    actualIntrinsicLocalOwnersPresentJan02 S v cut r Q owners V Qcopy B ∧
    B∩Xout=Dout

/-- Actual owner presence and final flag test are unchanged
on the real local canonical source whenever the true
queried final Bad bits are unchanged. Outside Bad may vary
and remains present in both full canonical seed subtypes. -/
theorem actualIntrinsicOwnerFlagPresenceReplayJan02
    (hBoundary:actualIntrinsicOwnerBoundaryAllJan02 S v cut r owners V Qcopy⊆Q)
    (hBad:Bad V Qcopy∩q.badRead=Bad V' Qcopy'∩q.badRead)
    (hOut:Bad V Qcopy∩Xout=Bad V' Qcopy'∩Xout):
    actualIntrinsicOwnerFlagPresentJan02 S v cut r Q owners Xout Dout V Qcopy (Bad V Qcopy)↔
      actualIntrinsicOwnerFlagPresentJan02 S v cut r Q owners Xout Dout V Qcopy (Bad V' Qcopy'):=by
  have hQ:actualIntrinsicSeedReadJan02 q=Q:=
    actualIntrinsicSeedBitsReadEqJan02 Q (owners.biUnion id)
  have hB:actualIntrinsicBadPresenceJan02 q (Bad V Qcopy)↔
      actualIntrinsicBadPresenceJan02 q (Bad V' Qcopy'):=by
    unfold actualIntrinsicBadPresenceJan02
    rw [hBad]
  have he:∀o∈owners,∀root,
      actualIntrinsicBadPresenceJan02 q (Bad V Qcopy)→
      (actualIntrinsicOwnerPresenceJan02 adj (actualIntrinsicSeedCompletionJan02 q (Bad V Qcopy)) o root↔
        actualIntrinsicOwnerPresenceJan02 adj (actualIntrinsicSeedCompletionJan02 q (Bad V' Qcopy')) o root):=by
    intro o ho root h
    apply actualIntrinsicOwnerPresenceLocalJan02
    intro s hs
    apply actualIntrinsicCanonicalSeedQueryReplayJan02 q _ _ h (hB.mp h) s
    rw [hQ]
    exact hBoundary (Finset.mem_biUnion.mpr ⟨o,ho,hs⟩)
  constructor
  · rintro ⟨h,ho,hf⟩
    refine ⟨hB.mp h,?_,hOut.symm.trans hf⟩
    intro o hm
    obtain ⟨root,hr,hp⟩:=ho o hm
    exact ⟨root,hr,(he o hm root h).mp hp⟩
  · rintro ⟨h,ho,hf⟩
    refine ⟨hB.mpr h,?_,hOut.trans hf⟩
    intro o hm
    obtain ⟨root,hr,hp⟩:=ho o hm
    exact ⟨root,hr,(he o hm root (hB.mpr h)).mpr hp⟩

/-- Actual output Bad depends on the actual fixed-output
coarse field and original fixed row threshold, not Qcopy
or old reconstructed fine gauge. Apply the exact original
one-time flag read predicate to the real physical fields
on the two local query sets. -/
theorem actualIntrinsicFixedOutputBadQueryReplayJan02
    (Z:Finset (NativeSite M.val))
    (hV:∀e∈actualOldFinalFlagOnlyReads432 (X V Qcopy) Z,
      (X V' Qcopy').V e=(X V Qcopy).V e):
    Bad V Qcopy∩Z=Bad V' Qcopy'∩Z:=by
  have h:=actualOldFinalFlagOnlyReads_local432 (X V Qcopy) Z (X V' Qcopy').V hV
  -- output masks are the actual original registered coarse
  -- chord/face thresholds, identical when coarse V is fixed.
  have he:actualOutputBadSites ({(X V Qcopy) with V:=(X V' Qcopy').V})=
      Bad V' Qcopy':=by rfl
  rw [he] at h
  exact h.symm

theorem actualIntrinsicOwnerFlagPresenceFromHeldJan02
    (hBoundary:actualIntrinsicOwnerBoundaryAllJan02 S v cut r owners V Qcopy⊆Q)
    (hQ:∀e∈actualOldFinalFlagOnlyReads432 (X V Qcopy) q.badRead,
      (X V' Qcopy').V e=(X V Qcopy).V e)
    (hOut:∀e∈actualOldFinalFlagOnlyReads432 (X V Qcopy) Xout,
      (X V' Qcopy').V e=(X V Qcopy).V e):
    actualIntrinsicOwnerFlagPresentJan02 S v cut r Q owners Xout Dout V Qcopy (Bad V Qcopy)↔
      actualIntrinsicOwnerFlagPresentJan02 S v cut r Q owners Xout Dout V Qcopy (Bad V' Qcopy'):=by
  apply actualIntrinsicOwnerFlagPresenceReplayJan02 S v cut r Q owners Xout Dout V Qcopy V' Qcopy'
      hBoundary
  · exact actualIntrinsicFixedOutputBadQueryReplayJan02 S v cut V Qcopy V' Qcopy' q.badRead hQ
  · exact actualIntrinsicFixedOutputBadQueryReplayJan02 S v cut V Qcopy V' Qcopy' Xout hOut


end
end Step17Source.Occupied.Marked
