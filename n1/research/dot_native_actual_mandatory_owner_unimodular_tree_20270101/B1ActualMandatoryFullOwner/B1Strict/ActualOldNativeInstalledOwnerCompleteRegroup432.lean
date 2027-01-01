import ActualOldNativePhysicalMandatoryAnchorDiameter432
import ActualOldNativeMandatoryProfileRegroup432
import ActualOldNativeFrozenOwnerRegroup432
/-! Exact source-level complete mandatory and frozen factor regroup:
the literal sum type of all active energy, all paired window log,
all likelihood and profile keys, plus every original frozen link.
The actual owner scalar is the existing installed constructor.
Background includes precisely unowned original mandatory queries.
No independent owner assignment or omitted frozen factor. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualChosenSeedSector851
open XuGap.NativeSchwartz XuGap.ActualSelectedEnergyRoster851 XuGap.ActualGeneratedMandatorySplit851
 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1MandatoryWholeMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {F B C K A H Seed:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H][Fintype Seed]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(L:ℕ)
 (sites:Seed→Finset (NativeSite m))(r:ℝ)(tree:Link n→Bool)
 (fine:H→F→NativeSite m)(noise:H→B→NativeSite m)(coarse:H→C→NativeSite m)
 (compl:H→K→NativeSite m)(affine:H→A→NativeSite m)
 (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β sg:ℂ)
 (covered bad:XuGap.ActualFiniteSU2OverlapU01.Site n→Bool)(χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
 (rlink:Link n→ℝ)(detLog:Link n→ℂ)(likelihood:ActualOldNativeReverseLikelihoodKey432 m→ℝ)
local instance b1MandatoryWholeOwnerFin:Fintype (originalFullSeedComponent851 sites r):=Fintype.ofFinite _
local instance b1MandatoryWholeOwnerEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 F B n
local notation "TagTy"=>ActualOldNativeReverseLikelihoodKey432 m
local notation "Key"=>(XuGap.ActualGeneratedMandatorySplit851.PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K) (De := Link n) (Tag := TagTy) (Pr := PrTy) selected)
local notation "frozen"=>(Finset.univ:Finset (Link n)).filter (fun e=>actualFrozenLink sites L r tree e=true)
local notation "fsite"=>fun e:Link n=>nativeCenteredParent (m:=m) L e.1
local notation "active"=>actualActiveLink sites L r tree
local notation "profile"=>actualOldNativeOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink
local notation "kindPr"=>(fun k:PrTy=>actualOldNativeOwnerProfileKind432 k)
local notation "anchorsDe"=>actualOldNativeDetPhysicalAnchors432 (m:=m) L
local notation "anchorsTag"=>actualOldNativeReverseLikelihoodAnchors432 (m:=m)
local notation "anchorsPr"=>actualOldNativeOwnerProfileAnchors432 X L covered active
local notation "kind"=>(XuGap.ActualGeneratedMandatorySplit851.physicalMandatoryKind (F := F) (B := B) (C := C) (K0 := K) (De := Link n) (Tag := TagTy) (Pr := PrTy) selected kindPr)
local notation "anchor"=>energyAnchor fine noise coarse compl affine
local notation "anchors"=>physicalMandatoryAnchors selected anchor anchorsDe anchorsTag anchorsPr
local notation "value"=>physicalMandatoryValue D w selected cur mean β detLog likelihood profile
local notation "ownerFactor"=>fun o=>actualOldNativeInstalledOwnerFactor432 sites r o fine noise coarse compl affine D w
 selected cur mean β frozen fsite sg anchorsDe anchorsTag anchorsPr kindPr detLog likelihood profile

theorem actualOldNativeInstalledOwnerCompleteRegroup432
    (hn:n=L*m)(hr:1≤r):
    ((∏l:Key,value l)*(∏_e∈frozen,sg⁻¹))=
      (∏l∈actualOldNativeMandatoryBackground432 sites r kind anchors,value l)*
      (∏o:originalFullSeedComponent851 sites r,ownerFactor o):=by
  classical
  have h1:=actualOldNativeMandatoryFullProduct432 sites r kind anchors (by linarith)
    (fun l x y hx hy=>actualOldNativePhysicalMandatoryAnchorDiameter432 X L selected anchor covered active hn r hr l x y hx hy)
    value
  have h2:=actualOldNativeFrozenPhysicalOwnerProduct432 sites L r tree hn hr sg
  rw [h1,h2,mul_assoc,←Finset.prod_mul_distrib]
  rfl
theorem actualOldNativeInstalledOwnerCompleteBroadSupport432
    (hn:n=L*m)(hr:1≤r)
    (hB:(∏l∈actualOldNativeMandatoryBackground432 sites r kind anchors,value l)*
      (∏o:originalFullSeedComponent851 sites r,ownerFactor o)≠0)
    (e:Link n)(he:active e=true):
    smallProfile χ (cchart*X.t) (rlink e)≠0:=by
  classical
  intro hz
  apply hB
  rw [←actualOldNativeInstalledOwnerCompleteRegroup432 X L sites r tree fine noise coarse compl affine D w selected cur mean β sg
    covered bad χ rho δ W cchart Sf Sn rlink detLog likelihood hn hr]
  let k:Key:=.inr (.inr (.inr (.inr (.inr (.inr (.inl e))))))
  -- The three outer right injections are the original mandatory
  -- det/tag/profile disjoint sum; within profile the fourth label
  -- is exactly the active broad-chart key.
  have hk:value k=0:=by
    simp [k,physicalMandatoryValue,actualOldNativeOwnerProfileValue432,he,hz]
  rw [Finset.prod_eq_zero (Finset.mem_univ k) hk,zero_mul]

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeInstalledOwnerCompleteRegroup432

#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeInstalledOwnerCompleteBroadSupport432
