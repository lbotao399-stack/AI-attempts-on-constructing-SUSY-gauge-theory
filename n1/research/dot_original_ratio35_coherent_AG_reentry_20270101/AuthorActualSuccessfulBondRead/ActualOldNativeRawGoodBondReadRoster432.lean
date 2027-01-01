import ActualOldNativeRawSuccessfulBondReadLocal432
/-! Complete physical read roster of the actual original successful
branch: both pair and root test arrays and all TagB sampled straight
lines. Duplicate links removed only in the support set, not products.
This includes the original successful branch tests, not axial fallback. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeGroupedPathPrice851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

def actualOldNativeRawGoodSiteReads432(y:Site m):Finset (Link n):=
  (Finset.univ.biUnion (fun p:Patch×Patch×Order=>
    (actualRouteReads (G.site y p.1) (G.pairPath y p.1 p.2.1 p.2.2)).toFinset)) ∪
  (Finset.univ.biUnion (fun p:Patch×Order=>
    (actualRouteReads (G.site y (G.root y)) (G.rootPath y p.1 p.2)).toFinset))

def actualOldNativeRawGoodBondReads432(e:Link m):Finset (Link n):=
  (actualOldNativeRawGoodSiteReads432 G e.1 ∪
    actualOldNativeRawGoodSiteReads432 G (advance e.1 e.2)) ∪
  (Finset.univ.biUnion (fun j:TagB=>
    (actualRouteReads (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2))).toFinset))

theorem actualOldNativeRawPairReadMem432(y:Site m)(i j:Patch)(o:Order)(l:Link n)
    (hl:l∈actualRouteReads (G.site y i) (G.pairPath y i j o)):
    l∈actualOldNativeRawGoodSiteReads432 G y:=by
  unfold actualOldNativeRawGoodSiteReads432
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(i,j,o),Finset.mem_univ _,List.mem_toFinset.mpr hl⟩)

theorem actualOldNativeRawRootReadMem432(y:Site m)(i:Patch)(o:Order)(l:Link n)
    (hl:l∈actualRouteReads (G.site y (G.root y)) (G.rootPath y i o)):
    l∈actualOldNativeRawGoodSiteReads432 G y:=by
  unfold actualOldNativeRawGoodSiteReads432
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i,o),Finset.mem_univ _,List.mem_toFinset.mpr hl⟩)

theorem actualOldNativeRawSiteTestReadLocal432(U V:Config n)(y:Site m)
    (hl:∀l∈actualOldNativeRawGoodSiteReads432 G y,U l=V l):
    rawSiteOK432 G U y↔rawSiteOK432 G V y:=by
  have hp:rawPair432 G U y=rawPair432 G V y:=by
    funext i j o
    exact actualTransportReads U V _ _ (fun l h=>hl l (actualOldNativeRawPairReadMem432 G y i j o l h))
  have hr:rawRoot432 G U y=rawRoot432 G V y:=by
    funext i o
    exact actualTransportReads U V _ _ (fun l h=>hl l (actualOldNativeRawRootReadMem432 G y i o l h))
  unfold rawSiteOK432
  rw [hp,hr]

theorem actualOldNativeRawGoodBondPairReads432(e:Link m)(y:Site m)(hy:y=e.1∨y=advance e.1 e.2)
    (i j:Patch)(o:Order)(l:Link n)(hl:l∈actualRouteReads (G.site y i) (G.pairPath y i j o)):
    l∈actualOldNativeRawGoodBondReads432 G e:=by
  unfold actualOldNativeRawGoodBondReads432
  apply Finset.mem_union_left
  rcases hy with rfl|rfl
  · exact Finset.mem_union_left _ (actualOldNativeRawPairReadMem432 G _ i j o l hl)
  · exact Finset.mem_union_right _ (actualOldNativeRawPairReadMem432 G _ i j o l hl)

theorem actualOldNativeRawGoodBondLineReads432(e:Link m)(j:TagB)(l:Link n)
    (hl:l∈actualRouteReads (G.site e.1 (G.sampleLeft e j)) (List.replicate G.L (.inl e.2))):
    l∈actualOldNativeRawGoodBondReads432 G e:=by
  unfold actualOldNativeRawGoodBondReads432
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩)

theorem actualOldNativeRawGoodBondTestReadLocal432(U V:Config n)(a:Site m→TagA)(e:Link m)
    (hl:∀l∈actualOldNativeRawGoodBondReads432 G e,U l=V l)
    (hU:rawSiteOK432 G U e.1∧rawSiteOK432 G U (advance e.1 e.2)∧rawBondOK432 G U a e):
    rawSiteOK432 G V e.1∧rawSiteOK432 G V (advance e.1 e.2)∧rawBondOK432 G V a e:=by
  have hL:= (actualOldNativeRawSiteTestReadLocal432 G U V e.1 (fun l h=>hl l
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))).mp hU.1
  have hR:= (actualOldNativeRawSiteTestReadLocal432 G U V (advance e.1 e.2) (fun l h=>hl l
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))).mp hU.2.1
  have he:=actualOldNativeRawSuccessfulBondAverageReadLocal432 G U V a e
    hU.1 hU.2.1 hL hR
    (fun y hy i j o l h=>hl l (actualOldNativeRawGoodBondPairReads432 G e y hy i j o l h))
    (fun j l h=>hl l (actualOldNativeRawGoodBondLineReads432 G e j l h))
  refine ⟨hL,hR,?_⟩
  unfold rawBondOK432 at *
  rw [←he]
  exact hU.2.2

end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawSiteTestReadLocal432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawGoodBondPairReads432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawGoodBondLineReads432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawGoodBondTestReadLocal432
