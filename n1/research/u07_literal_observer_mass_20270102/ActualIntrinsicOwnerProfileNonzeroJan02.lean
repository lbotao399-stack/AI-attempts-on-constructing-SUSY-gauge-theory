import ActualOldReverseLocalOwnerScalarWeight432
import ActualIntrinsicAssignedRepairBroadJan02
import ActualIntrinsicHardHoldInsertionJan02

/-! Actual original mandatory owner product detects each
compulsory physical profile without taking logarithms or
assuming positivity. Lift the actual typed profile roster
into the original physical mandatory query. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
  ActualGeneratedMandatorySplit851
open Step17Source.Occupied.HardTwo
noncomputable section
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C][DecidableEq Fr]
 [Fintype ι][DecidableEq ι]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local instance : DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
local notation "Mandatory"=>PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)
  (De:=De)(Tag:=Tag)(Pr:=Pr) G.selected

theorem actualOwnerProfileMandatoryMembershipJan02
    (owner:originalFullSeedComponent851 G.sites G.r)(p:Pr)
    (hp:p∈originalFullMandatoryQueries851 G.sites G.r G.kindPr G.anchorsPr owner):
    (Sum.inr (Sum.inr (Sum.inr p)):Mandatory)∈
      originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors owner:=by
  classical
  rw [originalFullMandatoryQueryMem851] at hp ⊢
  simpa [ActualOwnerGeometry.kind,ActualOwnerGeometry.anchors,physicalMandatoryKind,
    physicalMandatoryAnchors] using hp

theorem actualSelectedOwnerProfileNonzeroJan02(β:ℂ)
    (owner:originalFullSeedComponent851 G.sites G.r)(z:ι→ℝ)
    (h:actualOldReverseSelectedOwnerFactor432 G V β owner z≠0)
    (p:Pr)
    (hp:p∈originalFullMandatoryQueries851 G.sites G.r G.kindPr G.anchorsPr owner):
    V.profile z p≠0:=by
  classical
  intro hz
  have hm:=actualOwnerProfileMandatoryMembershipJan02 G owner p hp
  have hzero:actualMandatoryValue G V β
      (Sum.inr (Sum.inr (Sum.inr p)):Mandatory) z=0:=by
    simpa [actualMandatoryValue,physicalMandatoryValue] using hz
  apply h
  unfold actualOldReverseSelectedOwnerFactor432
  rw [Finset.prod_eq_zero hm hzero,zero_mul]

/-- Actual mandatory owner product at one raw sampled chart.
An existing original owner in the literal local roster cannot
silently lose one of its compulsory chart profiles. -/
theorem actualLocalOwnerProfileNonzeroJan02(β:ℂ)
    (owners:Finset (originalFullSeedComponent851 G.sites G.r))(z:ι→ℝ)
    (h:(∏o∈owners,actualOldReverseSelectedOwnerFactor432 G V β o z)≠0)
    (owner:originalFullSeedComponent851 G.sites G.r)(ho:owner∈owners)
    (p:Pr)
    (hp:p∈originalFullMandatoryQueries851 G.sites G.r G.kindPr G.anchorsPr owner):
    V.profile z p≠0:=by
  apply actualSelectedOwnerProfileNonzeroJan02 G V β owner z _ p hp
  intro hz
  exact h (Finset.prod_eq_zero ho hz)

end
end XuGap.ActualGeneratedComponentIntegrated851
