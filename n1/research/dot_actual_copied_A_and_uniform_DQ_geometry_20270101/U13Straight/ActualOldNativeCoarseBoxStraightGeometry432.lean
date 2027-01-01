import ActualOldNativeCoarseBoxPatchGeometry432

/-! Every actual positive stored predictor straight connector
on the four coarse boundary reads stays inside the same
common larger p+2L rectangle. Source corner has bit zero in
its own direction, and actual L steps end at bit-one corner.
No shortest periodic path or changed connector. Source-only. -/
noncomputable section
set_option maxHeartbeats 800000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
section
variable {n:ℕ}[NeZero n]
theorem actualOldFramePatchSiteInjective432(root:Site n)(p:ℕ)(hpn:p≤n):
    Function.Injective (actualOldFramePatchSite432 root p):=by
  intro x y h
  funext i
  apply Fin.ext
  have hh:=congrArg (fun u=>actualOldNativeCoord432 u i) h
  unfold actualOldFramePatchSite432 at hh
  simp only [actualOldNativeCoordEndSigned432,canonicalRoute_net] at hh
  have heq:((actualOldFramePatchOffset432 p x i:ℤ):ZMod n)=
      ((actualOldFramePatchOffset432 p y i:ℤ):ZMod n):=add_left_cancel hh
  have hd:= (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
  have hdiv:(n:ℤ)∣((x i).val:ℤ)-((y i).val:ℤ):=by
    have hz:((x i).val:ℤ)-((y i).val:ℤ)=-(actualOldFramePatchOffset432 p y i-actualOldFramePatchOffset432 p x i):=by
      unfold actualOldFramePatchOffset432
      ring
    rw [hz]
    exact dvd_neg.mpr hd
  obtain ⟨k,hk⟩:=hdiv
  have hn:0<(n:ℤ):=by exact_mod_cast NeZero.pos n
  have hx:((x i).val:ℤ)<n:=by exact_mod_cast (x i).isLt.trans_le hpn
  have hy:((y i).val:ℤ)<n:=by exact_mod_cast (y i).isLt.trans_le hpn
  have h0:0≤((x i).val:ℤ):=by positivity
  have h1:0≤((y i).val:ℤ):=by positivity
  have hk0:k=0:=by
    by_contra h'
    rcases lt_or_gt_of_ne h' with hneg|hpos
    · have hh: k≤-1:=by omega
      nlinarith [mul_le_mul_of_nonneg_left hh hn.le]
    · have hh:1≤k:=by omega
      nlinarith [mul_le_mul_of_nonneg_left hh hn.le]
  rw [hk0,mul_zero] at hk
  omega

def actualOldStraightPatchRead432(root:Site n)(p:ℕ)(i:Fin 4)(k:ℕ)
    (x:ActualStationaryRectPoint432 p):Link n:=
  (endSigned (actualOldFramePatchSite432 root p x) (List.replicate k (.inl i)),i)


end

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val

def actualOldBoundaryStartCorner432:Fin 4→Fin 4:=![0,1,3,0]
def actualOldBoundaryEndCorner432:Fin 4→Fin 4:=![1,2,2,3]

theorem actualOldBoundaryStoredStartCorner432(f:C)(s:Fin 4):
    (actualOldNativeCoarseBoundaryRead432 f s).1=
      actualOldNativeCoarseBoundaryVertex432 f (actualOldBoundaryStartCorner432 s):=by
  fin_cases s <;> rfl

theorem actualOldBoundaryStoredEndCorner432(f:C)(s:Fin 4):
    advance (actualOldNativeCoarseBoundaryRead432 f s).1 (actualOldNativeCoarseBoundaryRead432 f s).2=
      actualOldNativeCoarseBoundaryVertex432 f (actualOldBoundaryEndCorner432 s):=by
  fin_cases s <;> simp [actualOldNativeCoarseBoundaryRead432,actualOldNativeCoarseBoundaryVertex432,
    actualOldBoundaryEndCorner432,XuGap.ActualNativeAdditiveAxialCurl851.advance_comm]

theorem actualOldBoundaryStoredStartBit432(f:C)(s:Fin 4):
    actualOldCoarseBoxCornerBits432 f (actualOldBoundaryStartCorner432 s) (actualOldNativeCoarseBoundaryRead432 f s).2=false:=by
  have hij:orderedFaceAxis f.2 0≠orderedFaceAxis f.2 1:=
    ne_of_lt (actualOldNativePositiveFaceAxes432 f.2)
  fin_cases s<;>simp [actualOldCoarseBoxCornerBits432,actualOldBoundaryStartCorner432,
    actualOldNativeCoarseBoundaryRead432,hij,hij.symm]

def actualOldCoarseBoxStraightEmbed432(p L:ℕ)(bits:Fin 4→Bool)(i:Fin 4)
    (hi:bits i=false)(x:ActualStationaryRectPoint432 p)(k:Fin L):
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
    (f:C)(s:Fin 4)(x:ActualStationaryRectPoint432 p)(k:Fin L):
    let b:=actualOldNativeCoarseBoundaryRead432 f s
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
    by_cases h:j=(actualOldNativeCoarseBoundaryRead432 f s).2
    · subst j
      simp [actualOldCoarseBoxStraightEmbed432,actualRectRelativeLift432,signedNet,stepCount_replicate]
      push_cast;ring
    · simp [actualOldCoarseBoxStraightEmbed432,actualRectRelativeLift432,h,Ne.symm h,signedNet,stepCount_replicate]
  · rfl

end Step17Source.Occupied.Marked


#print axioms Step17Source.Occupied.Marked.actualOldFramePatchSiteInjective432
#print axioms Step17Source.Occupied.Marked.actualOldCoarseBoxStraightEmbedSite432
