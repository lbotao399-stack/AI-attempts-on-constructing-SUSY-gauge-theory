import ActualOldRegisteredFinePathParentSupport432
import ActualOldNativeCenteredForestCore432

/-! True stored lower positive link prefix, including negative predecessor.
This is a radius receipt on the original path, not path shortening. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldStoredReadPrefixEndpoint432(x:Site N.val)(p:List Step)
    (e:Link N.val)(he:e∈actualRouteReads x p):
    ∃v:List Step,v.length≤p.length∧endSigned x v=e.1:=by
  induction p generalizing x with
  | nil => simp [actualRouteReads] at he
  | cons s p ih =>
    simp only [actualRouteReads, Finset.mem_insert] at he
    rcases he with he|he
    · subst e
      cases s with
      | inl j => exact ⟨[],by simp,by simp [endSigned,stepStoredLink]⟩
      | inr j => exact ⟨[.inr j],by simp,by simp [endSigned,stepEnd,stepStoredLink]⟩
    · obtain ⟨v,hv,hend⟩:=ih (stepEnd x s) he
      exact ⟨s::v,by simp only [List.length_cons];omega,by simpa [endSigned] using hend⟩

theorem actualOldSignedNetLength432(p:List Step)(i:Fin 4):
    |signedNet p i|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:=List.count_le_length (a:=Sum.inl i : Step) (l:=p)
  have hm:=List.count_le_length (a:=Sum.inr i : Step) (l:=p)
  apply abs_le.mpr
  constructor <;> omega

theorem actualOldStoredPathEndpointRadius432(x:Site N.val)(p:List Step):
    nativeSupDist (toNativeSite x) (toNativeSite (endSigned x p))≤p.length:=by
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨signedNet p,?_,?_⟩
  · funext j
    unfold torusShift
    simpa [toNativeSite,actualOldNativeCoord432] using
      (actualOldNativeCoordEndSigned432 x p j).symm
  · exact actualOldSignedNetLength432 p

theorem actualOldStoredReadNativeRadius432(x:Site N.val)(p:List Step)
    (e:Link N.val)(he:e∈actualRouteReads x p):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤p.length:=by
  obtain ⟨v,hv,hend⟩:=actualOldStoredReadPrefixEndpoint432 x p e he
  rw [←hend]
  exact (actualOldStoredPathEndpointRadius432 x v).trans hv

theorem actualOldStoredReadFineParentRadius432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (x:Site N.val)(p:List Step)(e:Link N.val)(he:e∈actualRouteReads x p):
    nativeSupDist (nativeCenteredParent (m:=M.val) L x)
      (nativeCenteredParent (m:=M.val) L e.1)≤p.length/L+1:=
  actualOldCenteredParentDist432 L p.length hL hNM x e.1
    (actualOldStoredReadNativeRadius432 x p e he)

def actualOldFineParentWeakSet432(L:ℕ)(q:NativeSite M.val)(D:ℕ):Finset (Link N.val):=
  Finset.univ.filter fun e=>nativeSupDist q (nativeCenteredParent L e.1)≤D

def actualOldCoarseWeakSet432(q:NativeSite M.val)(D:ℕ):Finset (Link M.val):=
  Finset.univ.filter fun e=>nativeSupDist q (toNativeSite e.1)≤D

theorem actualOldFineWeakSetPathInside432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (q:NativeSite M.val)(D D0 R:ℕ)(x:Site N.val)(p:List Step)
    (hstart:nativeSupDist q (nativeCenteredParent L x)≤D0)
    (hp:p.length≤R)(hD:D0+R/L+1≤D)(e:Link N.val)(he:e∈actualRouteReads x p):
    e∈actualOldFineParentWeakSet432 (N:=N) L q D:=by
  simp only [actualOldFineParentWeakSet432,Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    _≤nativeSupDist q (nativeCenteredParent L x)+
        nativeSupDist (nativeCenteredParent L x) (nativeCenteredParent L e.1):=
      nativeSupTriangle _ _ _
    _≤D0+(R/L+1):=add_le_add hstart
      ((actualOldStoredReadFineParentRadius432 L hL hNM x p e he).trans
        (by exact add_le_add_right (Nat.div_le_div_right hp) 1))
    _≤D:=by omega

theorem actualOldCoarseWeakSetPathInside432(q:NativeSite M.val)(D D0 R:ℕ)
    (x:Site M.val)(p:List Step)(hstart:nativeSupDist q (toNativeSite x)≤D0)
    (hp:p.length≤R)(hD:D0+R≤D)(e:Link M.val)(he:e∈actualRouteReads x p):
    e∈actualOldCoarseWeakSet432 q D:=by
  simp only [actualOldCoarseWeakSet432,Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    _≤nativeSupDist q (toNativeSite x)+nativeSupDist (toNativeSite x) (toNativeSite e.1):=
      nativeSupTriangle _ _ _
    _≤D0+R:=add_le_add hstart ((actualOldStoredReadNativeRadius432 x p e he).trans hp)
    _≤D:=hD

end
end Step17Source.Occupied.Marked
