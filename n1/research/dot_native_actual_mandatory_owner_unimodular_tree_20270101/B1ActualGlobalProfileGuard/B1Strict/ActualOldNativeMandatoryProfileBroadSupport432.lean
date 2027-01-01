import ActualOldNativeMandatoryProfileRegroup432
import ActualOldNativeCompactLogHaarChart432
/-! Actual full original profile product, regrouped over the true
owner and background queries, implies every ACTIVE original broad
chart factor nonzero. This is the full literal profile source, not an
owner-local nonzero implication. Raw angle and held coordinate
instantiations remain distinct. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.NativeSchwartz XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
 XuGap.ActualRepairCompactAngle851 XuGap.ActualChosenSeedSector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1MandatoryBroadMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {F B C K Seed:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype Seed]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(L:ℕ)
  (sites:Seed→Finset (NativeSite m))(r:ℝ)(covered bad:XuGap.ActualFiniteSU2OverlapU01.Site n→Bool)(active:Link n→Bool)
  (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
local instance b1MandatoryBroadOwnerFin:Fintype (originalFullSeedComponent851 sites r):=Fintype.ofFinite _
local instance b1MandatoryBroadOwnerDecEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
local notation "kind"=> (fun k:ActualOldNativeOwnerProfileKey432 F B n=>actualOldNativeOwnerProfileKind432 k)
local notation "anchors"=>actualOldNativeOwnerProfileAnchors432 X L covered active
local notation "profile"=>(fun rlink:Link n→ℝ=>actualOldNativeOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink)
theorem actualOldNativeMandatoryRegroupBroadSupport432
    (hn:n=L*m)(hr:1≤r)(rlink:Link n→ℝ)
    (hB:(∏l∈actualOldNativeMandatoryBackground432 sites r kind anchors,profile rlink l)*
       (∏o:originalFullSeedComponent851 sites r,∏l∈originalFullMandatoryQueries851 sites r kind anchors o,profile rlink l)≠0)
    (e:Link n)(he:active e=true):
    smallProfile χ (cchart*X.t) (rlink e)≠0:=by
  classical
  have h:=actualOldNativeMandatoryProfileRegroup432 X L sites r covered active hn hr (profile rlink)
  rw [←h] at hB
  intro hz
  apply hB
  let key:ActualOldNativeOwnerProfileKey432 F B n:=.inr (.inr (.inr (.inl e)))
  have hk:profile rlink key=0:=by
    simp [key,actualOldNativeOwnerProfileValue432,he,hz]
  exact Finset.prod_eq_zero (Finset.mem_univ key) hk

theorem actualOldNativeMandatoryRawProfileRelativeHemisphere432
    (hn:n=L*m)(hr:1≤r)(q u:Link n→SU2)
    (ha:0<cchart*X.t)(hsmall:2*(cchart*X.t)<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)
    (hB:let rlink:=fun e=>angle (u e*(q e)⁻¹)
      (∏l∈actualOldNativeMandatoryBackground432 sites r kind anchors,profile rlink l)*
       (∏o:originalFullSeedComponent851 sites r,∏l∈originalFullMandatoryQueries851 sites r kind anchors o,profile rlink l)≠0)
    (e:Link n)(he:active e=true):
    u e∈actualOldNativeRelativeHemisphere432 (q e)∧
      actualOldNativeRelativePauliLog432 (q e) (u e)=actualOldCompactLogVector432 (u e*(q e)⁻¹):=by
  exact actualOldNativeRawBroadChartRelativeHemisphere432 (q e) (u e) χ (cchart*X.t) ha hsmall hχ
    (actualOldNativeMandatoryRegroupBroadSupport432 X L sites r covered bad active χ rho δ W cchart Sf Sn
      hn hr (fun e=>angle (u e*(q e)⁻¹)) hB e he)
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryRegroupBroadSupport432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryRawProfileRelativeHemisphere432
