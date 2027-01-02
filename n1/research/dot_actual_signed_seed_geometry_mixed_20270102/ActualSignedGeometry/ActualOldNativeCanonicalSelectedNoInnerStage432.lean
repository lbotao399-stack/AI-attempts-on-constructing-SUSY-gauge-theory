import ActualOldNativeCanonicalSelectedNoInner432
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

theorem actualOldNativeCanonicalSelectedNoInnerStage432 (cut:ℕ)
    (hLift:∀h i k,|(T h).lift i k|≤((step.J+3)*step.L:ℕ))
    (hr:200+12*((step.J+3:ℕ):ℝ)≤r)
    (hcut:(cut:ℝ)≤(step.L:ℝ)*r)
    (o:originalFullSeedComponent851 sites r)(h:H)(b:IR)
    (hi:actualInnerUnionMask sites r o (actualOldNativeAllChannelRowAnchor432 N M step.L (h,b))=true):
    actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag h b=false:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hL1:1≤(step.L:ℝ):=by exact_mod_cast step.hL
  have hcut':(cut:ℝ)/(step.L:ℝ)≤r:=(div_le_iff₀ hL).2 (by simpa [mul_comm] using hcut)
  have h4:(4:ℝ)/(step.L:ℝ)≤4:=(div_le_iff₀ hL).2 (by linarith)
  have hr0:200≤r:=by linarith [show 0≤((step.J+3:ℕ):ℝ) by positivity]
  have hFine:2*r≤10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2:=by
    push_cast
    rw [add_div]
    linarith
  have he:((5*step.L+12*((step.J+3)*step.L):ℕ):ℝ)/(step.L:ℝ)=5+12*((step.J+3:ℕ):ℝ):=by
    push_cast
    field_simp [hL.ne'] <;> ring
  have hNoise:2*r≤10*r-((5*step.L+12*((step.J+3)*step.L):ℕ):ℝ)/(step.L:ℝ)-2:=by
    rw [he]
    linarith
  exact actualOldNativeCanonicalSelectedNoInner432 (hNM:=hNM) T V sites r tag cut ((step.J+3)*step.L)
    hLift hFine hNoise o h b hi
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalSelectedNoInnerStage432
