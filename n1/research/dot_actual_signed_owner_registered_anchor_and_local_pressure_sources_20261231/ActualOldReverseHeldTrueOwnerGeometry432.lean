import ActualOldReverseSignedChartOwnerGeometry432
import ActualOldReversePhysicalFrozenRoster432
import ActualOldReverseHeldWeightedAffineOwnerValues432

/-! Actual old original selected owner geometry directly from the
actual copied reference table and its literal physical dF/dQ
possible-link lists. Same physical oriented initial anchors,
actual current geometry, true frozen mask, fixed weight 1/384.
No arbitrary selected role masks. The T source is the true copied
outer V, not raw Q(U). Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 ActualPhysicalRowPriceBinding851 ActualSixPhysicalRows851
  ActualGeneratedComponentIntegrated851 ActualGeneratedSeedGeometry851
  ActualGeneratedAffineMask851 ActualOwnerNativeAnchorAffineBind851
  ActualOldReversePhysicalOwnerGeometryValues432 ActualFiniteSU2OverlapU01
  ActualPredictorTrueMean851 NativeSchwartz
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{It Seed:Type}[Fintype It][Nonempty It][DecidableEq It][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)

def actualOldReverseHeldTrueOwnerGeometry432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
    (covered:Site N.val→Bool):
    ActualOwnerGeometry (Y:=NativeSite M.val)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=InputRow F B)(H:=H)(Fr:=Link N.val)(De:=Link N.val)
      (Tag:=ActualOldReverseLikelihoodKey432 M.val)(Pr:=ActualOldOwnerProfileKey432 F B N.val):=
  let Xref:=actualOldAllChannelCopiedInput432 T steps row v V cutC hnz cut
  let active:=actualActiveLink sites step.L r tree
  actualOldReverseSignedChartOwnerGeometry432 Xref cutF cutC sites r step.L tree
    (fun h=>actualOldOrdinaryPhysicalFinePotential432 cutF h cut) T.physicalDQReads
    (fun _ p=>p.1) (fun _=>(1/384:ℝ))
    (actualOldReverseFrozenRoster432 sites r step.L tree)
    (fun e=>nativeCenteredParent (m:=M.val) step.L e.1)
    (actualOldDetPhysicalAnchors432 (m:=M.val) step.L) anchorsTag
    (actualOldOwnerProfileAnchors432 (Xref actualFirstIdentityChannel432) step.L covered active)
    actualOldOwnerProfileKind432

/-- Exact selection mask of the actual native copied selected
Rows. This is a same-geometry statement BEFORE numerical
Gaussian substitution; actual complete dependencies remain
in the original registered read supports. -/
theorem actualOldReverseHeldTrueOwnerSelected432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (cutC:Paper.Lattice M)
    (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
    (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
    (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
    (covered:Site N.val→Bool)(h:H)(p:InputRow F B):
    (actualOldReverseHeldTrueOwnerGeometry432 T steps row v cutC hnz cut sites r tree anchorsTag covered).selected h p=
      physicalAffineSelected
        (actualOldOrdinarySelectFine432 (step:=step)(cutF:=cutF) sites r tree cut h)
        (actualOldOrdinarySelectNoise432 T sites r tree h) p:=rfl

end
end Step17Source.Occupied.Marked
