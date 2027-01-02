import ActualOldNativeRawTaggedPredictorCore432
import OriginalActualNativeGroupedPathPrice851
/-! Complete physical stored-link read roster for the ORIGINAL moving
raw predictor and reverse likelihood, including all successful
pair/root tests, every axial fallback tag (not just chosen), every
eligible edge and four stored plaquette factors, and all sampled
bond connectors. Finset support can deduplicate physical link reads;
the original numerical ordered path products are unchanged. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedRootedPredictor851 ActualNativeGroupedPathPrice851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

def actualOldNativeRawFullPairReads432(y:Site m):Finset (Link n):=
  Finset.univ.biUnion (fun p:Patch×Patch×Order=>
    (actualRouteReads (G.site y p.1) (G.pairPath y p.1 p.2.1 p.2.2)).toFinset)
def actualOldNativeRawFullRootReads432(y:Site m):Finset (Link n):=
  Finset.univ.biUnion (fun p:Patch×Order=>
    (actualRouteReads (G.site y (G.root y)) (G.rootPath y p.1 p.2)).toFinset)
def actualOldNativeRawFullAxialReads432(y:Site m):Finset (Link n):=
  Finset.univ.biUnion (fun p:TagA×Patch=>
    (actualRouteReads (G.axialRoot y p.1) (G.axialPath y p.1 p.2)).toFinset)
def actualOldNativeRawFullEdgeReads432(y:Site m):Finset (Link n):=
  Finset.univ.image (fun e:Edge=>(G.site y (G.edgeStart y e),G.edgeAxis y e))
def actualOldNativeRawFaceStoredReads432(x:Site n)(μ ν:Fin 4):Finset (Link n):=
  {(x,μ),(advance x μ,ν),(advance x ν,μ),(x,ν)}
def actualOldNativeRawFullFaceReads432(y:Site m):Finset (Link n):=
  Finset.univ.biUnion (fun p:Face=>actualOldNativeRawFaceStoredReads432
    (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2)
def actualOldNativeRawFullSiteReads432(y:Site m):Finset (Link n):=
  (actualOldNativeRawFullPairReads432 G y∪actualOldNativeRawFullRootReads432 G y)∪
    (actualOldNativeRawFullAxialReads432 G y∪
      (actualOldNativeRawFullEdgeReads432 G y∪actualOldNativeRawFullFaceReads432 G y))
def actualOldNativeRawFullStraightReads432(e:Link m):Finset (Link n):=
  Finset.univ.biUnion (fun j:TagB=>
    (actualRouteReads (G.site e.1 (G.sampleLeft e j))
      (List.replicate G.L (.inl e.2))).toFinset)
def actualOldNativeRawFullBondReads432(e:Link m):Finset (Link n):=
  (actualOldNativeRawFullSiteReads432 G e.1∪actualOldNativeRawFullSiteReads432 G (advance e.1 e.2))∪
    actualOldNativeRawFullStraightReads432 G e
def actualOldNativeRawFullLikelihoodReads432(l:Site m×Option (Fin 4)):Finset (Link n):=
  match l.2 with
  | none=>actualOldNativeRawFullSiteReads432 G l.1
  | some j=>actualOldNativeRawFullBondReads432 G (l.1,j)

theorem actualOldNativeRawFullPairMem432(y:Site m)(i j:Patch)(o:Order)(l:Link n)
    (hl:l∈actualRouteReads (G.site y i) (G.pairPath y i j o)):
    l∈actualOldNativeRawFullSiteReads432 G y:=by
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨(i,j,o),Finset.mem_univ _,List.mem_toFinset.mpr hl⟩))
theorem actualOldNativeRawFullRootMem432(y:Site m)(i:Patch)(o:Order)(l:Link n)
    (hl:l∈actualRouteReads (G.site y (G.root y)) (G.rootPath y i o)):
    l∈actualOldNativeRawFullSiteReads432 G y:=by
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨(i,o),Finset.mem_univ _,List.mem_toFinset.mpr hl⟩))
theorem actualOldNativeRawFullAxialMem432(y:Site m)(a:TagA)(i:Patch)(l:Link n)
    (hl:l∈actualRouteReads (G.axialRoot y a) (G.axialPath y a i)):
    l∈actualOldNativeRawFullSiteReads432 G y:=by
  exact Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨(a,i),Finset.mem_univ _,List.mem_toFinset.mpr hl⟩))
theorem actualOldNativeRawFullEdgeMem432(y:Site m)(e:Edge):
    (G.site y (G.edgeStart y e),G.edgeAxis y e)∈actualOldNativeRawFullSiteReads432 G y:=by
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩)))
theorem actualOldNativeRawFullFaceMem432(y:Site m)(p:Face)(l:Link n)
    (hl:l∈actualOldNativeRawFaceStoredReads432 (G.face y p).1 (G.face y p).2.1 (G.face y p).2.2):
    l∈actualOldNativeRawFullSiteReads432 G y:=by
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hl⟩)))
theorem actualOldNativeRawFullLineMem432(e:Link m)(j:TagB)(l:Link n)
    (hl:l∈actualRouteReads (G.site e.1 (G.sampleLeft e j)) (List.replicate G.L (.inl e.2))):
    l∈actualOldNativeRawFullBondReads432 G e:=by
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,List.mem_toFinset.mpr hl⟩)
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullPairMem432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullRootMem432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullAxialMem432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullEdgeMem432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullFaceMem432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawFullLineMem432
