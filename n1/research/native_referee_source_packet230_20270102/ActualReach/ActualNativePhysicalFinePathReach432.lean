import ActualOldNativeLocalPhysicalParentSupReach432
import ActualNativePhysicalPathReach432
import ActualOldNativePhysicalPrimitiveEndpoints432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualReplicaParent851
  XuGap.ActualRepairCompatiblePair851
open scoped Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "PS" => XuGap.ActualFiniteSU2OverlapU01.Site
theorem actualNativePhysicalParentPathLeftBound432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:PS n)(p:List Step):
    nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (endSigned x p))≤2*p.length:=by
  classical
  by_cases hp:p.length=0
  · have h:p=[]:=List.length_eq_zero_iff.mp hp
    subst p
    change nativeSupDist (nativeCenteredParent L x) (nativeCenteredParent L x)≤0
    apply Nat.find_min' (existsRadius _ _)
    refine ⟨fun _=>0,?_,?_⟩
    · funext j
      change nativeCenteredParent L x j+((0:ℤ):ZMod m)=nativeCenteredParent L x j
      simp
    · intro j
      norm_num
  · have h:=actualOldNativeLocalPhysicalParentSupReach432 L hL hn x (endSigned x p)
    have hD:=actualOldNativeWeakEndpointRadius432 x p
    have hdiv:=Nat.div_le_self (actualOldNativeBareBlockDist432 x (endSigned x p)) L
    change actualOldNativeBareBlockDist432 x (endSigned x p)≤p.length at hD
    omega
theorem actualNativePhysicalParentPathReadBound432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:PS n)(p:List Step)
    (e:Link n)(he:e∈actualRouteReads x p):
    nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L e.1)≤2*p.length:=by
  by_cases hp:p.length=0
  · have h:p=[]:=List.length_eq_zero_iff.mp hp
    subst p
    simp [actualRouteReads] at he
  · have h:=actualOldNativeLocalPhysicalParentReadReach432 L hL hn x p e he
    have hdiv:=Nat.div_le_self p.length L
    omega
theorem actualNativePhysicalParentPathRightBound432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:PS n)(p:List Step)
    (e:Link n)(he:e∈actualRouteReads x p):
    nativeSupDist (nativeCenteredParent (m:=m) L (endSigned x p)) (nativeCenteredParent (m:=m) L e.1)≤4*p.length:=by
  apply (actualOldNativeWeakSupTriangle432 _ (nativeCenteredParent L x) _).trans
  rw [actualOldNativeWeakSupSymm432 (nativeCenteredParent L (endSigned x p)) (nativeCenteredParent L x)]
  have h1:=actualNativePhysicalParentPathLeftBound432 L hL hn x p
  have h2:=actualNativePhysicalParentPathReadBound432 L hL hn x p e he
  omega

def actualNativePhysicalCorrectorReach432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm a)
      (fun i=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun j=>nativeCenteredParent (m:=m) L (actualOldNativeCompressionFineSite432 L hL hn j)) s a where
  len i j p:=(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length
  weight i j p:=rfl
  endpoints i j p hp:=by
    let x:=actualOldNativeCompressionFineSite432 L hL hn i
    let y:=actualOldNativeCompressionFineSite432 L hL hn j
    let w:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)
    have he:endSigned x w=y:=by
      by_contra h;exact hp (by simp [actualOldNativeCompressionCorrector432,x,y,w,h])
    change nativeSupDist (nativeCenteredParent L x) (nativeCenteredParent L y)≤4*w.length
    rw [←he]
    exact (actualNativePhysicalParentPathLeftBound432 L hL hn x w).trans (by omega)
  left i j p hp r hr:=by
    obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her]
    have h:=actualNativePhysicalParentPathReadBound432 L hL hn (actualOldNativeCompressionFineSite432 L hL hn i)
      (canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)) e he
    exact h.trans (by omega)
  right i j p hp r hr:=by
    let x:=actualOldNativeCompressionFineSite432 L hL hn i
    let y:=actualOldNativeCompressionFineSite432 L hL hn j
    let w:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)
    have he:endSigned x w=y:=by
      by_contra h;exact hp (by simp [actualOldNativeCompressionCorrector432,x,y,w,h])
    obtain ⟨e,he',her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her]
    change nativeSupDist (nativeCenteredParent L y) (nativeCenteredParent L e.1)≤4*w.length
    rw [←he]
    exact actualNativePhysicalParentPathRightBound432 L hL hn x w e he'
def actualNativePhysicalSmoothReach432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalPathReach432 (actualOldNativeSmoothColorColumn432 L hL hn U cut rm a)
      (fun i=>nativeCenteredParent (m:=m) L i.1) (fun j=>toNativeSite j.1) s a where
  len _ _ p:=(actualOldNativeSmoothPathRoute432 L p).length
  weight _ _ _:=rfl
  endpoints i j p hp:=by
    let w:=actualOldNativeSmoothPathRoute432 L p
    have he:endSigned i.1 w=fineCenter L hL hn j.1 ∧ i.2=j.2:=by
      by_contra h;exact hp (by simp [actualOldNativeSmoothColorColumn432,w,h])
    rw [←actualOldNativeLocalPhysicalParentCenter432 L hL hn j.1,←he.1]
    exact (actualNativePhysicalParentPathLeftBound432 L hL hn i.1 w).trans (by change 2*w.length≤4*w.length; omega)
  left i j p hp r hr:=by
    obtain ⟨e,he,her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her]
    exact (actualNativePhysicalParentPathReadBound432 L hL hn _ _ e he).trans (by omega)
  right i j p hp r hr:=by
    let w:=actualOldNativeSmoothPathRoute432 L p
    have he:endSigned i.1 w=fineCenter L hL hn j.1 ∧ i.2=j.2:=by
      by_contra h;exact hp (by simp [actualOldNativeSmoothColorColumn432,w,h])
    obtain ⟨e,he',her⟩:=List.mem_flatMap.mp hr
    rw [hs e r her,←actualOldNativeLocalPhysicalParentCenter432 L hL hn j.1,←he.1]
    exact actualNativePhysicalParentPathRightBound432 L hL hn i.1 w e he'

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCorrectorReach432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalSmoothReach432
