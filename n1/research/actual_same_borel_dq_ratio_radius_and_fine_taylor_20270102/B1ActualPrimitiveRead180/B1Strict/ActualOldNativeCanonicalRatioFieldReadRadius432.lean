import ActualOldNativeCanonicalRatioFieldValueLocal432
import ActualOldNativeRawLPhysicalValueRadius432
import ActualOldNativeRawOffsetPhysicalValueRadius432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ContDiff
open Filter
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaParent851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualSixPhysicalRows851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualSelectedWindowMean851 XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualRepairCompatiblePair851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1ActualRatioFieldRadiusN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1ActualRatioFieldRadiusM : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1ActualRatioFieldRadiusNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ

variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)





variable {Seed:Type}[Fintype Seed]
local instance b1ActualRatioFieldRadiusMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sf"=>actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "af"=>actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen v.t χfrozen

local instance b1ActualRatioFieldRadiusActive:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen

variable (V':Config M.val)(UF':Config N.val)
local notation "Anew"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V' axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF' dchart cfrozen χfrozen
local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M
local notation "x"=>actualOldNativePhysicalColumnAnchor432 N M step.L
local notation "y"=>actualOldNativeAllChannelRowAnchor432 N M step.L
set_option maxHeartbeats 3000000

local notation "Act"=>ActualOldOrdinaryActiveCol432 N M step.L sites r tree
local notation "loc"=>(Function.Embedding.mk Subtype.val Subtype.val_injective:Act↪Col)
local notation "O"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r

def actualOldNativeCanonicalRowFieldValueRadius432(step:ActualOrdinaryHistoryStep)(cut P:ℕ)(Ds B:ℝ):ℝ:=
  max B (max (actualOldNativeRawLPhysicalValueRadius432 step cut P B) (actualOldNativeRawOffsetPhysicalValueRadius432 step cut P Ds))

theorem actualOldNativeCanonicalRowCoarseValueReadRadius432(P:ℕ)(Ds:ℝ)(hOdd:step.L%2=1)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (rr:IR)(e:Link M.val)(he:e∈actualOldNativeCanonicalRowCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut P Ds rr):
    dist (y rr) (toNativeSite e.1)≤actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds (actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P):=by
  classical
  let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
  have hB:0≤B:=by
    unfold B actualOldNativeCanonicalRowSupportRadius432
    exact (show (0:ℝ)≤((cut+4:ℕ):ℝ)/(step.L:ℝ)+3 by positivity).trans (le_max_left _ _)
  change e∈actualOldNativeRawOffsetCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut Ds rr ∪
    (actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr).biUnion (fun q=>
      insert (physicalParent (m:=M.val) step.L q.1.1,q.1.2)
      (actualOldNativeRawLCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut rr q)) at he
  rcases Finset.mem_union.mp he with he|he
  · exact (actualOldNativeRawOffsetCoarseValueReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut P Ds hOdd hLift rr e he).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨q,hq,he⟩:=Finset.mem_biUnion.mp he
    have hq':dist (y rr) (x q)≤B:=(Finset.mem_filter.mp hq).2
    rcases Finset.mem_insert.mp he with rfl|he
    · have hh:toNativeSite (physicalParent (m:=M.val) step.L q.1.1)=x q:=by funext i;exact fromNativeSiteCoord _ i
      rw [hh]
      exact hq'.trans (le_max_left _ _)
    · exact (actualOldNativeRawLCoarseValueReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut P B hB hOdd hLift rr q hq' e he).trans
        ((le_max_left _ _).trans (le_max_right _ _))

theorem actualOldNativeCanonicalRowFrozenValueReadRadius432(P:ℕ)(rr:IR)(e:Link N.val)
    (he:e∈actualOldNativeCanonicalRowFrozenValueReads432 (step:=step) cut P rr):
    dist (y rr) (nativeCenteredParent (m:=M.val) step.L e.1)≤actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P:=by
  change e∈(actualOldNativeCanonicalLValueColumns432 (step:=step) cut P rr).image Prod.fst at he
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp he
  exact (Finset.mem_filter.mp hq).2

theorem actualOldNativeCanonicalRatioVertexCoarseFieldReadRadius432(P:ℕ)(Ds:ℝ)(hOdd:step.L%2=1)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (z:Col)(e:Link M.val)(he:e∈actualOldNativeCanonicalRatioVertexCoarseFieldReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut r P Ds z):
    let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
    dist (x z) (toNativeSite e.1)≤3*B+2*(r/10+2)+actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B:=by
  intro B
  obtain ⟨rr,hrr,he⟩:=Finset.mem_biUnion.mp he
  exact (dist_triangle _ (y rr) _).trans (add_le_add (Finset.mem_filter.mp hrr).2
    (actualOldNativeCanonicalRowCoarseValueReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut P Ds hOdd hLift rr e he))

theorem actualOldNativeCanonicalRatioVertexFrozenFieldReadRadius432(P:ℕ)(z:Col)(e:Link N.val)
    (he:e∈actualOldNativeCanonicalRatioVertexFrozenFieldReads432 (M:=M) (step:=step) cut r P z):
    let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
    dist (x z) (nativeCenteredParent (m:=M.val) step.L e.1)≤3*B+2*(r/10+2)+B:=by
  intro B
  obtain ⟨rr,hrr,he⟩:=Finset.mem_biUnion.mp he
  exact (dist_triangle _ (y rr) _).trans (add_le_add (Finset.mem_filter.mp hrr).2
    (actualOldNativeCanonicalRowFrozenValueReadRadius432 (step:=step) cut P rr e he))

theorem actualOldNativeCanonicalRatioFieldReadsInCover432(P b0:ℕ)(Ds:ℝ)(hOdd:step.L%2=1)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (q:RatioLabel Col Act)
    (hBall:let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
      3*B+2*(r/10+2)+actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B≤(b0:ℝ)):
    let Cover:=actualOldNativeRatioReadSiteSupport432 N M step.L loc b0 q
    (∀e∈actualOldNativeCanonicalRatioCoarseFieldReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut sites r tag P Ds q,toNativeSite e.1∈Cover)∧
    (∀e∈actualOldNativeCanonicalRatioFrozenFieldReads432 (hNM:=hNM) cut sites r tag P q,nativeCenteredParent (m:=M.val) step.L e.1∈Cover):=by
  intro Cover
  let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
  have hc(z:Col)(hz:z∈ratioFullReads loc q)(u:NativeSite M.val)(hu:dist (x z) u≤(b0:ℝ)):u∈Cover:=by
    apply (actualOldNativeRatioReadSiteCover432 N M step.L loc b0 q u).2
    refine ⟨x z,Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr hz,rfl⟩,?_⟩
    rw [dist_comm] at hu
    change (nativeSupDist u (x z):ℝ)≤(b0:ℝ) at hu
    exact_mod_cast hu
  constructor
  · intro e he
    obtain ⟨z,hz,he⟩:=Finset.mem_biUnion.mp he
    exact hc z (List.mem_toFinset.mp hz) _ ((actualOldNativeCanonicalRatioVertexCoarseFieldReadRadius432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut r P Ds hOdd hLift z e he).trans hBall)
  · intro e he
    obtain ⟨z,hz,he⟩:=Finset.mem_biUnion.mp he
    have hf:=actualOldNativeCanonicalRatioVertexFrozenFieldReadRadius432 (step:=step) cut r P z e he
    have hBcap:B≤actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B:=le_max_left _ _
    change 3*B+2*(r/10+2)+actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B≤(b0:ℝ) at hBall
    change dist (x z) (nativeCenteredParent (m:=M.val) step.L e.1)≤3*B+2*(r/10+2)+B at hf
    exact hc z (List.mem_toFinset.mp hz) _ (by linarith)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRowCoarseValueReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRowFrozenValueReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioVertexCoarseFieldReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioVertexFrozenFieldReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioFieldReadsInCover432
