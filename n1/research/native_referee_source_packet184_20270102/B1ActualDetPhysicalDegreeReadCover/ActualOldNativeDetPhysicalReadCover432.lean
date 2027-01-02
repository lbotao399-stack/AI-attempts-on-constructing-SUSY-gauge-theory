import ActualOldNativeDetActualDegreeReadHit432
import ActualOldNativeRatioPhysicalReadCover432
/-! Actual original determinant full read support is the union of b-balls
at every physical parent of every true stored scalar read vertex. No
trace root only, no deduplication of ordered actual labels. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1DetCovN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetCovM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetCovMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)
def actualOldNativeDetReadCenterSet432(l:Label):Finset (NativeSite M.val):=
  (actualFirstPhysicalDeterminantReads432 l).toFinset.image (actualOldNativePhysicalColumnAnchor432 N M L)
def actualOldNativeDetReadSiteSupport432(b:ℕ)(l:Label):Finset (NativeSite M.val):=
  (actualFirstPhysicalDeterminantReads432 l).toFinset.biUnion (fun p=>actualOldNativeRatioReadSiteBall432 N M L p b)
theorem actualOldNativeDetReadCenterCard432(l:Label):
    (actualOldNativeDetReadCenterSet432 N M L l).card≤(actualFirstPhysicalDeterminantReads432 l).length:=by
  exact Finset.card_image_le.trans (List.toFinset_card_le _)
theorem actualOldNativeDetReadSiteCover432(b:ℕ)(l:Label)(x:NativeSite M.val):
    x∈actualOldNativeDetReadSiteSupport432 N M L b l↔
      ∃p∈actualFirstPhysicalDeterminantReads432 l,x∈actualOldNativeRatioReadSiteBall432 N M L p b:=by
  simp only [actualOldNativeDetReadSiteSupport432,Finset.mem_biUnion,List.mem_toFinset]
theorem actualOldNativeDetWindowReadCenterCard432(ref:Bool)(i x:Col)(k:ℕ)(w:Fin k→Col):
    (actualOldNativeDetReadCenterSet432 N M L (.windowTail ref i x k w)).card≤k+3:=by
  refine (actualOldNativeDetReadCenterCard432 N M L _).trans ?_
  simp [actualFirstPhysicalDeterminantReads432,actualFirstDeterminantRead432] <;> omega
theorem actualOldNativeDetCovReadCenterCard432(i:Col)(k:ℕ)(w:Fin k→Col):
    (actualOldNativeDetReadCenterSet432 N M L (.covarianceTail i k w)).card≤k+2:=by
  refine (actualOldNativeDetReadCenterCard432 N M L _).trans ?_
  simp [actualFirstPhysicalDeterminantReads432,actualFirstDeterminantRead432] <;> omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetReadCenterCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetReadSiteCover432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetWindowReadCenterCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetCovReadCenterCard432
