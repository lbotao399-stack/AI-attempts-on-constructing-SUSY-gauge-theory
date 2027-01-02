import ActualOldNativeAllChannelHeldEnergyBank432
import OriginalActualOwnerNativeAnchorAffineBind851
import ActualOldNativeGeneratedOwnerSelectedCurrent432

/-! Literal original signed raw/affine anchor and selected parent masks.
The annular comparison is filled only on unselected labels. This exact
selected-current rebind shows those arbitrary fill values never enter
the physical negative affine exponent. One 1/384 raw weight and
one sqrt(1/384) affine weight, no duplicate normalization. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualOwnerNativeAnchorAffineBind851
  XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualGeneratedOwnerData851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b7AffineWeightNeZeroN : NeZero N.val:=⟨N.ne_zero⟩
local instance b7AffineWeightNeZeroM : NeZero M.val:=⟨M.ne_zero⟩
local instance b7AffineWeightMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "IR"=>XuGap.ActualSixPhysicalRows851.InputRow (RegisteredFace N.val) (Link M.val)
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)(cut:ℕ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "sel"=>actualOldNativeCanonicalSelectedParent432 (hNM:=hNM) T V cut sites r tag
local notation "fine"=>actualOldNativeOwnerFineAnchor432 (N:=N) (M:=M) step.L
local notation "noise"=>actualOldNativeOwnerNoiseAnchor432 (M:=M)

theorem actualOldNativeOwnerAffineAnchorSelected432(h:H):
    physicalAffineAnchor (fine h) (noise h)=(fun b:IR=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)) ∧
    physicalAffineSelected (sf h) (sb h)=sel h:=by
  constructor
  · funext b
    rcases b with ⟨p,i,a⟩|⟨q,a⟩
    · exact (actualOldNativeOwnerAffineAnchorFine432 (N:=N) (M:=M) step.L h p i a).symm
    · exact (actualOldNativeOwnerAffineAnchorNoise432 (N:=N) (M:=M) step.L h q a).symm
  · funext b
    cases b <;> rfl

theorem actualOldNativeOwnerWeightSum432:
    (∑h:H,(1/384:ℝ))=1:=by
  have hc:Fintype.card H=384:=by decide
  simp [hc] <;> norm_num

theorem actualOldNativeOwnerActualWeightedAffineRebind432
    (own:NativeSite M.val→Bool)(cur:H→IR→ℝ)
    (af:H→RegisteredFace N.val→Fin 2→Fin 3→ℝ)(ab:H→RegisteredBond M.val→Fin 3→ℝ)
    (hf:∀h p i c,sf h p=true→af h p i c=cur h (.inl (p,i,c))/Real.sqrt (1/384:ℝ))
    (hb:∀h q c,sb h q=true→ab h q c=cur h (.inr (q,c))/Real.sqrt (1/384:ℝ)):
    ∀h:H,negativeAffine own (physicalAffineAnchor (fine h) (noise h))
      (physicalAffineSelected (sf h) (sb h)) (weightedPhysicalAffine (1/384:ℝ) (af h) (ab h))=
      negativeAffine own (fun b:IR=>actualOldNativeAllChannelRowAnchor432 N M step.L (h,b)) (sel h) (cur h):=by
  intro h
  obtain ⟨ha,hs⟩:=actualOldNativeOwnerAffineAnchorSelected432 (hNM:=hNM) T V sites r tag cut h
  rw [ha,hs]
  apply actualNegativeAffineSelectedCong432
  intro b _ hsel
  rcases b with ⟨p,i,c⟩|⟨q,c⟩
  · change sf h p=true at hsel
    change Real.sqrt (1/384:ℝ)*af h p i c=_
    rw [hf h p i c hsel]
    field_simp [show Real.sqrt (1/384:ℝ)≠0 by positivity]
  · change sb h q=true at hsel
    change Real.sqrt (1/384:ℝ)*ab h q c=_
    rw [hb h q c hsel]
    field_simp [show Real.sqrt (1/384:ℝ)≠0 by positivity]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerAffineAnchorSelected432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerWeightSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerActualWeightedAffineRebind432
