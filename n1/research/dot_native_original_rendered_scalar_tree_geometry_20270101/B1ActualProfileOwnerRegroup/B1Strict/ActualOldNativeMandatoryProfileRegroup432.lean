import ActualOldNativeMandatoryQueryPartition432
import ActualOldNativeMandatoryProfileAnchorDiameter432
import ActualOldNativeOwnerBackgroundPartitionReceiver432
/-! Literal original mandatory profile query factorization by the true
full seed components and their exact background. No chosen owner
callback. The actual five profile key constructors and original
anchor geometry are unchanged. -/
namespace XuGap.NativeSchwartz
open XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
variable {X Seed Label : Type} [PseudoMetricSpace X] [Fintype X] [Fintype Seed] [Fintype Label]
variable (sites:Seed→Finset X)(r:ℝ)(kind:Label→OriginalShortMandatoryKind851)
  (anchors:Label→Finset X)
local instance b1MandatoryOwnerFintype:Fintype (originalFullSeedComponent851 sites r):=Fintype.ofFinite _
local instance b1MandatoryOwnerDecEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
theorem actualOldNativeMandatoryFullProduct432
    (hr:0≤r)(hdiam:∀l x y,x∈anchors l→y∈anchors l→dist x y≤8*r)
    (f:Label→ℂ):
    (∏l:Label,f l)=
      (∏l∈actualOldNativeMandatoryBackground432 sites r kind anchors,f l)*
      (∏o:originalFullSeedComponent851 sites r,∏l∈originalFullMandatoryQueries851 sites r kind anchors o,f l):=by
  classical
  let fiber:Option (originalFullSeedComponent851 sites r)→Finset Label:=
    fun o=>match o with
    | none=>actualOldNativeMandatoryBackground432 sites r kind anchors
    | some o=>originalFullMandatoryQueries851 sites r kind anchors o
  have hfiber:∀o:Option (originalFullSeedComponent851 sites r),
      fiber o=Finset.univ.filter (fun l=>actualOldNativeMandatoryOwnerOf432 sites r kind anchors l=o):=by
    intro o
    ext l
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and]
    cases o with
    | none=>exact (actualOldNativeMandatoryOwnerNone432 sites r kind anchors l).symm
    | some o=>exact (actualOldNativeMandatoryOwnerSome432 sites r kind anchors hr hdiam l o).symm
  exact actualOldNativeOwnerBackgroundProduct432 (actualOldNativeMandatoryOwnerOf432 sites r kind anchors) fiber f hfiber
end
end XuGap.NativeSchwartz

namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.NativeSchwartz XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 4000000
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1MandatoryRegroupMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {F B C K Seed:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype Seed]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(L:ℕ)
  (sites:Seed→Finset (NativeSite m))(r:ℝ)(covered:XuGap.ActualFiniteSU2OverlapU01.Site n→Bool)(active:Link n→Bool)
local instance b1MandatoryRegroupOwnerFintype:Fintype (originalFullSeedComponent851 sites r):=Fintype.ofFinite _
local instance b1MandatoryRegroupOwnerDecEq:DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
local notation "kind" => (fun k:ActualOldNativeOwnerProfileKey432 F B n=>actualOldNativeOwnerProfileKind432 k)
local notation "anchors" => actualOldNativeOwnerProfileAnchors432 X L covered active
theorem actualOldNativeMandatoryProfileRegroup432
    (hn:n=L*m)(hr:1≤r)(f:ActualOldNativeOwnerProfileKey432 F B n→ℂ):
    (∏l,f l)=
      (∏l∈actualOldNativeMandatoryBackground432 sites r kind anchors,f l)*
      (∏o:originalFullSeedComponent851 sites r,∏l∈originalFullMandatoryQueries851 sites r kind anchors o,f l):=
  actualOldNativeMandatoryFullProduct432 sites r kind anchors (by linarith)
    (fun k x y hx hy=>actualOldNativeMandatoryProfileAnchorDiameter432 X L hn r hr covered active k x y hx hy) f
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.NativeSchwartz.actualOldNativeMandatoryFullProduct432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryProfileRegroup432
