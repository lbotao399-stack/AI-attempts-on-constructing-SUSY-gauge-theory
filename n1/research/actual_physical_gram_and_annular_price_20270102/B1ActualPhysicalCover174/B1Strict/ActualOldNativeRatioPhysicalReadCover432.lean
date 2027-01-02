import ActualOldNativeRatioPhysicalColumnBallCard432
import ActualOldNativeRatioSupportRootSum432
/-! Actual native coarse-site support cover of the literal ordered ratio
read list. A b-ball costs one cover unit, not its O(b^4) sites. Every
interior and endpoint occurrence remains in the ordered label. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualCenteredCellLabelCount851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1ReadCoverN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1ReadCoverM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1ReadCoverMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {I:Type}[Fintype I][DecidableEq I]
def actualOldNativeRatioReadCenterSet432(loc:I↪Col)(l:RatioLabel Col I):Finset (NativeSite M.val):=
  (ratioFullReads loc l).toFinset.image (actualOldNativePhysicalColumnAnchor432 N M L)
def actualOldNativeRatioReadSiteBall432(p:Col)(b:ℕ):Finset (NativeSite M.val):=
  Finset.univ.filter (fun x=>nativeSupDist x (actualOldNativePhysicalColumnAnchor432 N M L p)≤b)
def actualOldNativeRatioReadSiteSupport432(loc:I↪Col)(b:ℕ)(l:RatioLabel Col I):Finset (NativeSite M.val):=
  actualOldNativeRatioSupportUnion432 loc (fun p=>actualOldNativeRatioReadSiteBall432 N M L p b) l

theorem actualOldNativeRatioReadCenterCard432(loc:I↪Col)(l:RatioLabel Col I):
    (actualOldNativeRatioReadCenterSet432 N M L loc l).card≤(ratioFullReads loc l).length:=by
  unfold actualOldNativeRatioReadCenterSet432
  exact Finset.card_image_le.trans (List.toFinset_card_le _)

theorem actualOldNativeRatioReadSiteCover432(loc:I↪Col)(b:ℕ)(l:RatioLabel Col I)(x:NativeSite M.val):
    x∈actualOldNativeRatioReadSiteSupport432 N M L loc b l↔
      ∃c∈actualOldNativeRatioReadCenterSet432 N M L loc l,nativeSupDist x c≤b:=by
  unfold actualOldNativeRatioReadSiteSupport432 actualOldNativeRatioSupportUnion432 actualOldNativeRatioReadCenterSet432
  constructor
  · intro h
    obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp h
    exact ⟨_,Finset.mem_image.mpr ⟨p,hp,rfl⟩,(Finset.mem_filter.mp hx).2⟩
  · rintro ⟨c,hc,hx⟩
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

theorem actualOldNativeRatioReadSiteRootCard432(hL:0<L)(hNM:N.val=L*M.val)(b:ℕ)(x:NativeSite M.val):
    ((Finset.univ:Finset Col).filter (fun p=>x∈actualOldNativeRatioReadSiteBall432 N M L p b)).card≤(2*b+1)^4*(12*L^4):=by
  have he:((Finset.univ:Finset Col).filter (fun p=>x∈actualOldNativeRatioReadSiteBall432 N M L p b))=
    Finset.univ.filter (fun p=>nativeSupDist x (actualOldNativePhysicalColumnAnchor432 N M L p)≤b):=by
    ext p
    simp [actualOldNativeRatioReadSiteBall432]
  rw [he]
  exact actualOldNativeRatioPhysicalColumnBallCard432 N M L hL hNM x b

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioReadCenterCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioReadSiteCover432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioReadSiteRootCard432
