import ActualOldNativeRawFullBondLikelihoodReadLocal432
import ActualOldNativeSharedRawFullReadRadius432
/-! Literal shared raw geometry: all-branch guard and fallback support lies
in the same sharp coarse-parent ball. Includes actual eligibility edge
and sorted plaquette stored factors, without assuming successful tests. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
  (member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
  (δF δQ Cn:ℝ)
local notation "G" => (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn)

theorem actualOldNativeSharedRawFullBondLocal432
    (U V:Config N.val)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
    (hδ:δQ≤1)(e:Link M.val)(P:ℕ)(hLift:∀i k,|T.lift i k|≤(P:ℤ))
    (hl:∀f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite e.1)
      (2*((step.L+8*P)/step.L)+3),U f=V f):
    rawPredictor432 G U a b hδ e=rawPredictor432 G V a b hδ e ∧
      actualOldNativeRawReverseLikelihood432 G U a b (e.1,some e.2)=
      actualOldNativeRawReverseLikelihood432 G V a b (e.1,some e.2):=by
  have hr:=actualOldNativeSharedRawFullReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e P hLift
  dsimp only at hr
  have hh:∀f∈actualOldNativeRawFullBondReads432 G e,U f=V f:=fun f hf=>hl f (hr.2 hf)
  exact ⟨actualOldNativeRawFullPredictorLocal432 G U V a b hδ e hh,
    actualOldNativeRawFullLikelihoodLocal432 G U V a b (e.1,some e.2) hh⟩

theorem actualOldNativeSharedRawFullSiteLikelihoodLocal432
    (U V:Config N.val)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
    (y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(P:ℕ)(hLift:∀i k,|T.lift i k|≤(P:ℤ))
    (hl:∀f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite y)
      (2*((step.L+8*P)/step.L)+3),U f=V f):
    actualOldNativeRawReverseLikelihood432 G U a b (y,none)=
      actualOldNativeRawReverseLikelihood432 G V a b (y,none):=by
  have hr:=actualOldNativeSharedRawFullReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (y,0) P hLift
  dsimp only at hr
  exact actualOldNativeRawFullLikelihoodLocal432 G U V a b (y,none)
    (fun f hf=>hl f (hr.1 y (Or.inl rfl) hf))

theorem actualOldNativeSharedRawFullNativeKeyRadius432
    (key:ActualOldNativeReverseLikelihoodKey432 M.val)(P:ℕ)
    (hLift:∀i k,|T.lift i k|≤(P:ℤ)):
    actualOldNativeRawFullLikelihoodKeyReads432 G key⊆
      actualOldFineParentWeakSet432 (N:=N) step.L key.1 (2*((step.L+8*P)/step.L)+3):=by
  obtain ⟨x,o⟩:=key
  let y:=fromNativeSite x
  have hy:toNativeSite y=x:=by
    funext j
    exact fromNativeSiteCoord x j
  cases o with
  | none=>
    have hr:=actualOldNativeSharedRawFullReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (y,0) P hLift
    dsimp only at hr
    change actualOldNativeRawFullSiteReads432 G y⊆_
    simpa only [hy] using hr.1 y (Or.inl rfl)
  | some j=>
    have hr:=actualOldNativeSharedRawFullReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (y,j) P hLift
    dsimp only at hr
    change actualOldNativeRawFullBondReads432 G (y,j)⊆_
    simpa only [hy] using hr.2

theorem actualOldNativeSharedRawFullNativeKeyLocal432
    (U V:Config N.val)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
    (key:ActualOldNativeReverseLikelihoodKey432 M.val)(P:ℕ)
    (hLift:∀i k,|T.lift i k|≤(P:ℤ))
    (hl:∀f∈actualOldFineParentWeakSet432 (N:=N) step.L key.1
      (2*((step.L+8*P)/step.L)+3),U f=V f):
    actualOldNativeRawReverseLikelihoodKey432 G U a b key=actualOldNativeRawReverseLikelihoodKey432 G V a b key:=by
  apply actualOldNativeRawFullLikelihoodKeyLocal432 G U V a b key
  exact fun f hf=>hl f (actualOldNativeSharedRawFullNativeKeyRadius432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn key P hLift hf)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawFullBondLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawFullSiteLikelihoodLocal432

#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawFullNativeKeyRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawFullNativeKeyLocal432
