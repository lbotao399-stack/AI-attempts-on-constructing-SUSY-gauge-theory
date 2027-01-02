import ActualOldNativeAllChannelHeldEnergyBank432
import ActualPaperSelectedFineSeedClearance432
import ActualOldNativeSelectedNoiseSeedClearance432
import OriginalActualInnerUnionReserve851
/-! Original actual canonical selected parent cannot lie in the
actual inner 20r seed masks when both literal fine/noise clearance
margins hold. The proof uses the genuine selected read and its true
signed anchor, not a new potential or arbitrary hNoInner callback. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualInnerUnionReserve851 XuGap.ActualInnerOwnerRefinement851
  NativeSchwartz XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag

theorem actualOldNativeCanonicalSelectedNoInner432 (cut P:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (hFineMargin:2*r≤10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2)
    (hNoiseMargin:2*r≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (o:originalFullSeedComponent851 sites r)(h:H)(b:IR)
    (hi:actualInnerUnionMask sites r o (actualOldNativeAllChannelRowAnchor432 N M step.L (h,b))=true):
    actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b=false:=by
  classical
  by_contra hn
  have hs:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b=true:=by
    cases hsel:actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b <;> simp_all
  obtain ⟨A,hA,hAi⟩:=(actualInnerUnionMem sites r o _).mp hi
  obtain ⟨s,hs0,y,hy,hd⟩:=(actualInnerMaskMem sites r A _).mp hAi
  rcases b with ⟨f,i,c⟩ | ⟨b,c⟩
  · have hf:=actualPaperSelectedFineAnchorFar432 (hNM:=hNM) sites r tree cut h f
        (by simpa [actualOldNativeCanonicalSelectedParent432] using hs) s y hy
    change dist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1)) y≤2*r at hd
    linarith only [hf,hd,hFineMargin]
  · have hb:=actualOldNativeSelectedNoiseAnchorFar432 (hNM:=hNM) sites r tree T V P hLift h b
        (by simpa [actualOldNativeCanonicalSelectedParent432] using hs) s y hy
    change dist (toNativeSite (actualOldNativeAffineSignedSite432 h b.1)) y≤2*r at hd
    linarith only [hb,hd,hNoiseMargin]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSelectedNoInner432
