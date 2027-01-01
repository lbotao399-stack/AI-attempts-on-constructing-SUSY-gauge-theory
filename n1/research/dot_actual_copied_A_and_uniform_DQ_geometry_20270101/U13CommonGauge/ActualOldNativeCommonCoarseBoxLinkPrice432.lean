import ActualOldNativeCommonAxialGaugeRectangle432
import ActualOldNativeRawSharedPairTotalL1432
import ActualOldNativeCoarseBoxParentRadius432

/-! One actual common axial gauge on the larger rectangle,
pricing each of the four endpoint internal patch sums and
each true positive stored boundary connector read set by
its same full internal physical link sum. No duplicate
gauge draws or overlap assumption. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualReplicaParent851 
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val

def actualOldStraightPatchReadSet432(root:Site N.val)(p L:ℕ)(i:Fin 4):Finset (Link N.val):=by
  classical exact Finset.univ.biUnion (fun k:Fin L=>Finset.univ.image (actualOldStraightPatchRead432 root p i k.val))

theorem actualOldCoarseBoxSmallPatchLinksSubset432
    (p L:ℕ)(hp:0<p)(hL:0<L)(hNM:N.val=L*M.val)(f:C)(k:Fin 4):
    actualOldRectInternalLinkSet432 (fineCenter L hL hNM (actualOldNativeCoarseBoundaryVertex432 f k)) p⊆
      actualOldRectInternalLinkSet432 (fineCenter L hL hNM f.1) (p+2*L):=by
  classical
  intro l hl
  obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp hl
  let bits:=actualOldCoarseBoxCornerBits432 f k
  let E:ActualOldRectInternalEdgeIndex432 (p+2*L):=
    ⟨(actualOldCoarseBoxPatchEmbed432 p L bits e.val.1,e.val.2),
      actualOldCoarseBoxPatchInternal432 p L bits e.val.1 e.val.2 e.property⟩
  refine Finset.mem_image.mpr ⟨E,Finset.mem_univ _,?_⟩
  unfold actualOldRectInternalLinkRead432
  exact Prod.ext (actualOldCoarseBoxPatchSite432 p L hp hL hNM f k e.val.1) rfl

theorem actualOldCoarseBoxStraightLinksSubset432
    (p L:ℕ)(hp:0<p)(hL:0<L)(hNM:N.val=L*M.val)(f:C)(s:Fin 4):
    let b:=actualOldNativeCoarseBoundaryRead432 f s
    actualOldStraightPatchReadSet432 (fineCenter L hL hNM b.1) p L b.2⊆
      actualOldRectInternalLinkSet432 (fineCenter L hL hNM f.1) (p+2*L):=by
  classical
  dsimp only
  intro l hl
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp hl
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hk
  let b:=actualOldNativeCoarseBoundaryRead432 f s
  let bits:=actualOldCoarseBoxCornerBits432 f (actualOldBoundaryStartCorner432 s)
  let E:=actualOldCoarseBoxStraightEmbed432 p L bits b.2 (actualOldBoundaryStoredStartBit432 f s) x k
  exact Finset.mem_image.mpr ⟨E,Finset.mem_univ _,(actualOldCoarseBoxStraightEmbedSite432 p L hp hL hNM f s x k).symm⟩

/-- Positive physical sum over a small rectangle's internal
links, once, equals its finite internal rectangle price. -/
theorem actualOldRectInternalChordSet432(U:Config N.val)(root:Site N.val)(p:ℕ)(hp:p≤N.val):
    (∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,
      actualOldRectInternalPrice432 p (fun x i=>chord (U (actualOldFramePatchSite432 root p x,i))) x i)=
    ∑e∈actualOldRectInternalLinkSet432 root p,chord (U e):=by
  classical
  rw [actualOldRectInternalLinkSetSum432 U root p hp]
  let Q:=ActualStationaryRectPoint432 p×Fin 4
  let P:=fun q:Q=>actualOldRectInternalEdge432 p q.1 q.2
  let F:=fun q:Q=>chord (U (actualOldFramePatchSite432 root p q.1,q.2))
  let f:=fun q:Q=>if P q then F q else 0
  have hsum:(∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,f (x,i))=∑q:Q,f q:=(Fintype.sum_prod_type f).symm
  change (∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,f (x,i))=_
  rw [hsum]
  change (∑q:Q,if P q then F q else 0)=∑q:ActualOldRectInternalEdgeIndex432 p,F q.val
  rw [←Finset.sum_filter]
  have hEq: (Finset.univ:Finset (ActualOldRectInternalEdgeIndex432 p))=(Finset.univ:Finset Q).subtype P:=by
    ext q;constructor
    · intro _;exact Finset.mem_subtype.mpr (Finset.mem_univ _)
    · intro _;exact Finset.mem_univ _
  rw [hEq]
  exact (Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset Q)) F (p:=P)).symm

/-- One deterministic common gauge per physical coarse face,
with numerical budget in its exact full internal raw rectangle.
All small endpoint patches and straight read sets satisfy
the same bound, not four independently fitted gauges. -/
theorem actualOldCommonCoarseBoxLinkPrice432
    (U:Config N.val)(p L:ℕ)(hp:0<p)(hL:0<L)(hNM:N.val=L*M.val)
    (hLarge:p+2*L≤N.val)(f:C)(o:FrameOrder):
    ∃g:Site N.val→SU2,
      (∀k:Fin 4,
        (∑x:ActualStationaryRectPoint432 p,∑i:Fin 4,
          actualOldRectInternalPrice432 p (fun x i=>chord (actualOldLocalGaugeField432 g U
            (actualOldFramePatchSite432 (fineCenter L hL hNM (actualOldNativeCoarseBoundaryVertex432 f k)) p x,i))) x i)
        ≤2*((p+2*L:ℕ):ℝ)*actualOldRectOrderedFaceSum432 U (fineCenter L hL hNM f.1) (p+2*L)) ∧
      (∀s:Fin 4,
        let b:=actualOldNativeCoarseBoundaryRead432 f s
        (∑e∈actualOldStraightPatchReadSet432 (fineCenter L hL hNM b.1) p L b.2,chord (actualOldLocalGaugeField432 g U e))≤
          2*((p+2*L:ℕ):ℝ)*actualOldRectOrderedFaceSum432 U (fineCenter L hL hNM f.1) (p+2*L)):=by
  classical
  obtain ⟨g,hg⟩:=actualOldRectCommonAxialGaugeBound432 U (fineCenter L hL hNM f.1) (p+2*L)
    (by omega) hLarge o
  refine ⟨g,?_,?_⟩
  · intro k
    rw [actualOldRectInternalChordSet432 _ _ p (by omega)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (actualOldCoarseBoxSmallPatchLinksSubset432 p L hp hL hNM f k)
      (fun _ _ _=>Real.sqrt_nonneg _)).trans hg
  · intro s
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (actualOldCoarseBoxStraightLinksSubset432 p L hp hL hNM f s)
      (fun _ _ _=>Real.sqrt_nonneg _)).trans hg

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldCommonCoarseBoxLinkPrice432
