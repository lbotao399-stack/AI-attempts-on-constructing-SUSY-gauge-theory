import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ActualOldNativeRawGoodBondReadRoster432
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 ActualNativeGroupedPathPrice851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
theorem actualOldNativeAnnularRawRouteReadLength432(x:Site n)(p:List Step):
    (actualRouteReads x p).length=p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [actualRouteReads,ih]
theorem actualOldNativeAnnularRawSiteReadCard432(y:Site m)(K:ℕ)
    (hP:∀i j o,(G.pairPath y i j o).length≤K)
    (hR:∀i o,(G.rootPath y i o).length≤K):
    (actualOldNativeRawGoodSiteReads432 G y).card≤
      (Fintype.card (Patch×Patch×Order)+Fintype.card (Patch×Order))*K:=by
  unfold actualOldNativeRawGoodSiteReads432
  refine (Finset.card_union_le _ _).trans ?_
  have hp:((Finset.univ:Finset (Patch×Patch×Order)).biUnion (fun p=>
    (actualRouteReads (G.site y p.1) (G.pairPath y p.1 p.2.1 p.2.2)).toFinset)).card≤
      Fintype.card (Patch×Patch×Order)*K:=by
    refine (Finset.card_biUnion_le).trans ?_
    calc
      _≤∑_:Patch×Patch×Order,K:=Finset.sum_le_sum (fun p _=>by
        refine (List.toFinset_card_le _).trans ?_
        rw [actualOldNativeAnnularRawRouteReadLength432]
        exact hP p.1 p.2.1 p.2.2)
      _=_:=by simp [nsmul_eq_mul]
  have hr:((Finset.univ:Finset (Patch×Order)).biUnion (fun p=>
    (actualRouteReads (G.site y (G.root y)) (G.rootPath y p.1 p.2)).toFinset)).card≤
      Fintype.card (Patch×Order)*K:=by
    refine (Finset.card_biUnion_le).trans ?_
    calc
      _≤∑_:Patch×Order,K:=Finset.sum_le_sum (fun p _=>by
        refine (List.toFinset_card_le _).trans ?_
        rw [actualOldNativeAnnularRawRouteReadLength432]
        exact hR p.1 p.2)
      _=_:=by simp [nsmul_eq_mul]
  exact (add_le_add hp hr).trans_eq (by ring)
theorem actualOldNativeAnnularRawGoodReadCard432(e:Link m)(K:ℕ)
    (hP:∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,(G.pairPath y i j o).length≤K)
    (hR:∀y,(y=e.1∨y=advance e.1 e.2)→∀i o,(G.rootPath y i o).length≤K):
    (actualOldNativeRawGoodBondReads432 G e).card≤
      2*((Fintype.card (Patch×Patch×Order)+Fintype.card (Patch×Order))*K)+
        Fintype.card TagB*G.L:=by
  unfold actualOldNativeRawGoodBondReads432
  refine (Finset.card_union_le _ _).trans ?_
  have hs:= (Finset.card_union_le _ _).trans (add_le_add
    (actualOldNativeAnnularRawSiteReadCard432 G e.1 K (hP _ (Or.inl rfl)) (hR _ (Or.inl rfl)))
    (actualOldNativeAnnularRawSiteReadCard432 G (advance e.1 e.2) K (hP _ (Or.inr rfl)) (hR _ (Or.inr rfl))))
  have hb:((Finset.univ:Finset TagB).biUnion (fun j=>
    (actualRouteReads (G.site e.1 (G.sampleLeft e j)) (List.replicate G.L (.inl e.2))).toFinset)).card≤
      Fintype.card TagB*G.L:=by
    refine (Finset.card_biUnion_le).trans ?_
    calc
      _≤∑_:TagB,G.L:=Finset.sum_le_sum (fun j _=>by
        refine (List.toFinset_card_le _).trans ?_
        rw [actualOldNativeAnnularRawRouteReadLength432,List.length_replicate])
      _=_:=by simp [nsmul_eq_mul]
  exact (add_le_add hs hb).trans_eq (by ring)
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeAnnularRawSiteReadCard432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeAnnularRawGoodReadCard432
