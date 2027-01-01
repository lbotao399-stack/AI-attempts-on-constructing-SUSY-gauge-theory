import ActualOldNativeRawLocalTreePrefixEndpoint432
/-! The actual root-to-site ordered path transport fixes the entire
literal local tree mask, and depends only on that mask's original stored
link values. Both orientations use the same stored link and prefix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldNativeRawLocalTreeGauge432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(U:Config N.val)(x:Site N.val):SU2:=
  signedTransport U (actualOldNativeCenteredRoot432 step.L step.hL hn x)
    (actualOldNativeRawLocalTreeRoute432 step.L tag x)

theorem actualOldNativeRawLocalTreeGaugePrefix432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(U:Config N.val)(x:Site N.val)(p q:List Step)
    (h:actualOldNativeRawLocalTreeRoute432 step.L tag x=p++q):
    actualOldNativeRawLocalTreeGauge432 step hn tag U
      (endSigned (actualOldNativeCenteredRoot432 step.L step.hL hn x) p)=
      signedTransport U (actualOldNativeCenteredRoot432 step.L step.hL hn x) p:=by
  unfold actualOldNativeRawLocalTreeGauge432
  rw [actualOldRawLocalPrefixRoot432 step hn tag x p q h,
    actualOldRawLocalPrefixCanonicalRoute432 step hn tag x p q h]

theorem actualOldNativeRawLocalTreeGaugeCenteredRootOne432(step:ActualOrdinaryHistoryStep)
    (hn:N.val=step.L*M.val)(tag:Site M.val→FrameOrder)(U:Config N.val)(x:Site N.val):
    actualOldNativeRawLocalTreeGauge432 step hn tag U
      (actualOldNativeCenteredRoot432 step.L step.hL hn x)=1:=by
  have h:=actualOldNativeRawLocalTreeGaugePrefix432 step hn tag U x []
    (actualOldNativeRawLocalTreeRoute432 step.L tag x) rfl
  simpa [endSigned,signedTransport] using h

theorem actualOldNativeRawLocalTreeGaugeMaskOne432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(U:Config N.val)(e:Link N.val)
    (he:actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true):
    actualOldNativeRawLocalTreeGauge432 step hn tag U e.1 * U e *
      (actualOldNativeRawLocalTreeGauge432 step hn tag U (advance e.1 e.2))⁻¹=1:=by
  classical
  have hR:∃x:Site N.val,e∈actualRouteReads (actualOldNativeCenteredRoot432 step.L step.hL hn x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x):=by
    simpa [actualOldNativeRawLocalTreeMask432] using he
  obtain ⟨x,hx⟩:=hR
  let r:=actualOldNativeCenteredRoot432 step.L step.hL hn x
  obtain ⟨p,s,q,hshape,hread⟩:=actualOldRawLocalStoredRouteReadSplit432 r _ e hx
  have hshape':actualOldNativeRawLocalTreeRoute432 step.L tag x=(p++[s])++q:=by
    simpa [List.append_assoc] using hshape
  have hp:=actualOldNativeRawLocalTreeGaugePrefix432 step hn tag U x p (s::q) hshape
  have hp':=actualOldNativeRawLocalTreeGaugePrefix432 step hn tag U x (p++[s]) q hshape'
  change actualOldNativeRawLocalTreeGauge432 step hn tag U (endSigned r p)=signedTransport U r p at hp
  change actualOldNativeRawLocalTreeGauge432 step hn tag U (endSigned r (p++[s]))=signedTransport U r (p++[s]) at hp'
  rw [signedTransport_append,endSigned_append] at hp'
  simp only [endSigned,signedTransport,mul_one] at hp'
  subst e
  cases s with
  | inl j=>
    simp only [stepStoredLink,stepUnit,stepEnd] at hp' ⊢
    rw [hp,hp']
    group
  | inr j=>
    simp only [stepStoredLink,stepUnit,stepEnd,advance_retreat] at hp' ⊢
    rw [hp,hp']
    group

theorem actualOldNativeRawLocalTreeGaugeDepends432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (tag:Site M.val→FrameOrder)(U V:Config N.val)
    (h:∀e,actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true→U e=V e):
    actualOldNativeRawLocalTreeGauge432 step hn tag U=actualOldNativeRawLocalTreeGauge432 step hn tag V:=by
  classical
  funext x
  unfold actualOldNativeRawLocalTreeGauge432
  apply actualTransportReads
  intro e he
  apply h
  simp only [actualOldNativeRawLocalTreeMask432,decide_eq_true_eq]
  exact ⟨x,he⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeGaugePrefix432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeGaugeCenteredRootOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeGaugeMaskOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeGaugeDepends432
