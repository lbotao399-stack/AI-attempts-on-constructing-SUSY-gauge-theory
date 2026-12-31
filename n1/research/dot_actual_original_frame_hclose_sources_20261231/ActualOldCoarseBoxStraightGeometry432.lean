import ActualOldCoarseBoxPatchGeometry432

/-! Every actual positive stored predictor straight connector
on the four coarse boundary reads stays inside the same
common larger p+2L rectangle. Source corner has bit zero in
its own direction, and actual L steps end at bit-one corner.
No shortest periodic path or changed connector. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val

def actualOldBoundaryStartCorner432:Fin 4→Fin 4:=![0,1,3,0]
def actualOldBoundaryEndCorner432:Fin 4→Fin 4:=![1,2,2,3]

theorem actualOldBoundaryStoredStartCorner432(f:C)(s:Fin 4):
    (actualOldCoarseBoundaryRead432 f s).1=
      actualOldCoarseBoundaryVertex432 f (actualOldBoundaryStartCorner432 s):=by
  fin_cases s <;> rfl

theorem actualOldBoundaryStoredEndCorner432(f:C)(s:Fin 4):
    advance (actualOldCoarseBoundaryRead432 f s).1 (actualOldCoarseBoundaryRead432 f s).2=
      actualOldCoarseBoundaryVertex432 f (actualOldBoundaryEndCorner432 s):=by
  fin_cases s <;> simp [actualOldCoarseBoundaryRead432,actualOldCoarseBoundaryVertex432,
    actualOldBoundaryEndCorner432,XuGap.ActualNativeAdditiveAxialCurl851.advance_comm]

theorem actualOldBoundaryStoredStartBit432(f:C)(s:Fin 4):
    actualOldCoarseBoxCornerBits432 f (actualOldBoundaryStartCorner432 s) (actualOldCoarseBoundaryRead432 f s).2=false:=by
  have hij:orderedFaceAxis f.2 0≠orderedFaceAxis f.2 1:=
    ne_of_lt (actualOldSharpRegisteredAxesIncreasing432 f.2)
  fin_cases s<;>simp [actualOldCoarseBoxCornerBits432,actualOldBoundaryStartCorner432,
    actualOldCoarseBoundaryRead432,hij,hij.symm]

def actualOldCoarseBoxStraightEmbed432(p L:ℕ)(bits:Fin 4→Bool)(i:Fin 4)
    (hi:bits i=false)(x:ActualOldFramePatchIndex432 p)(k:Fin L):
    ActualOldRectInternalEdgeIndex432 (p+2*L):=
  ⟨((fun j=>⟨(actualOldCoarseBoxPatchEmbed432 p L bits x j).val+
    (if j=i then k.val else 0),by
      by_cases h:j=i
      · subst j
        simp [actualOldCoarseBoxPatchEmbed432,hi]
        have hx:=(x i).isLt
        have hk:=k.isLt
        omega
      · simp [h]⟩),i),by
    unfold actualOldRectInternalEdge432 actualOldCoarseBoxPatchEmbed432
    simp [hi]
    have hx:=(x i).isLt
    have hk:=k.isLt
    omega⟩

theorem actualOldCoarseBoxStraightEmbedSite432
    (p L:ℕ)(hp:0<p)(hL:0<L)(hNM:N.val=L*M.val)
    (f:C)(s:Fin 4)(x:ActualOldFramePatchIndex432 p)(k:Fin L):
    let b:=actualOldCoarseBoundaryRead432 f s
    let bits:=actualOldCoarseBoxCornerBits432 f (actualOldBoundaryStartCorner432 s)
    let e:=actualOldCoarseBoxStraightEmbed432 p L bits b.2 (actualOldBoundaryStoredStartBit432 f s) x k
    actualOldStraightPatchRead432 (fineCenter L hL hNM b.1) p b.2 k.val x=
      (actualOldFramePatchSite432 (fineCenter L hL hNM f.1) (p+2*L) e.val.1,e.val.2):=by
  dsimp only
  apply Prod.ext
  · apply siteCoordInjective
    intro j
    change actualOldNativeCoord432 _ j=actualOldNativeCoord432 _ j
    unfold actualOldStraightPatchRead432
    rw [actualOldNativeCoordEndSigned432,actualOldBoundaryStoredStartCorner432,
      ←actualOldCoarseBoxPatchSite432 p L hp hL hNM f (actualOldBoundaryStartCorner432 s) x]
    rw [actualOldNativeRectSiteCoord432,actualOldNativeRectSiteCoord432]
    by_cases h:j=(actualOldCoarseBoundaryRead432 f s).2
    · subst j
      simp [actualOldCoarseBoxStraightEmbed432,actualRectRelativeLift432,signedNet,stepCount_replicate]
      push_cast;ring
    · simp [actualOldCoarseBoxStraightEmbed432,actualRectRelativeLift432,h,Ne.symm h,signedNet,stepCount_replicate]
  · rfl

end Step17Source.Occupied.Marked
