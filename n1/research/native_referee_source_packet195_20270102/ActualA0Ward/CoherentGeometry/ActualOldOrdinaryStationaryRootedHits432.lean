import ActualOldOrdinaryStationaryRootedGeometry432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
def actualOldOrdinaryStationaryRootHits432(b:Fin 4→Bool)(x:Site N)(e:Link N):List ActualOldOrdinaryStationaryFaceHit432:=
  Classical.choose (actualOldOrdinaryStationarySameLiftFaceRoster432 _ _ (actualOldOrdinaryStationaryRootSameLift432 b x e))
theorem actualOldOrdinaryStationaryRootHitsEval432(b:Fin 4→Bool)(x:Site N)(e:Link N)(A:Cochain N):
    A e-gradient (fun v=>sumSigned A x (actualOldOrdinaryStationaryShortestRoute432 b x v)) e=
      sumSigned A x (actualOldOrdinaryStationaryWroute432 b x e)+
      ((actualOldOrdinaryStationaryRootHits432 b x e).map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum:=by
  have hh:=(Classical.choose_spec (actualOldOrdinaryStationarySameLiftFaceRoster432 _ _ (actualOldOrdinaryStationaryRootSameLift432 b x e))).1 N A x
  change sumSigned A x (actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) e)-sumSigned A x (actualOldOrdinaryStationaryWroute432 b x e)=((actualOldOrdinaryStationaryRootHits432 b x e).map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum at hh
  rw [actualOldOrdinaryStationaryRootLoopEval432 A x _ (actualOldOrdinaryStationaryShortestRouteEnd432 b x)] at hh
  linarith
def actualOldOrdinaryStationaryFaceRosterWeight432(a:ℝ)(hs:List ActualOldOrdinaryStationaryFaceHit432):ℝ:=
  (hs.map (fun h=>|(h.sign:ℝ)| *Real.exp (a*h.stem.length))).sum
theorem actualOldOrdinaryStationaryFaceRosterWeightBound432(a:ℝ)(ha:0≤a)(hs:List ActualOldOrdinaryStationaryFaceHit432)(D:ℕ)(hh:∀h∈hs,h.stem.length≤D∧|h.sign|≤1):
    actualOldOrdinaryStationaryFaceRosterWeight432 a hs≤(hs.length:ℝ)*Real.exp (a*D):=by
  induction hs with
  | nil=>simp [actualOldOrdinaryStationaryFaceRosterWeight432]
  | cons h hs ih=>
    have h0:=hh h (by simp)
    have ht:=ih (fun h hh' => hh h (by simp [hh']))
    have hsign:|(h.sign:ℝ)|≤1:=by exact_mod_cast h0.2
    have hlen:Real.exp (a*h.stem.length)≤Real.exp (a*D):=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast h0.1) ha)
    have hprice:|(h.sign:ℝ)| *Real.exp (a*h.stem.length)≤Real.exp (a*D):=by calc
      _≤1*Real.exp (a*D):=mul_le_mul hsign hlen (by positivity) (by positivity)
      _=_:=one_mul _
    unfold actualOldOrdinaryStationaryFaceRosterWeight432 at ht ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith
theorem actualOldOrdinaryStationaryRootHitsLiftWeight432(b:Fin 4→Bool)(x:Site N)(d:LiftVector)(j:Fin 4)(a:ℝ)(ha:0≤a):
    actualOldOrdinaryStationaryFaceRosterWeight432 a (actualOldOrdinaryStationaryRootHits432 b x (endSigned x (canonicalRoute d),j))≤
      36*(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (8*a)*Real.exp (6*a*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  let e:Link N:=(endSigned x (canonicalRoute d),j)
  let D:=actualOrdinaryEllCoverLength432 d
  let p:=actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) e
  let q:=actualOldOrdinaryStationaryWroute432 b x e
  let hs:=actualOldOrdinaryStationaryRootHits432 b x e
  have hp:p.length≤2*D+2:=actualOldOrdinaryStationaryRootLoopLiftLength432 b x d j
  have hq:q.length≤p.length:=actualOldOrdinaryStationaryWrouteLength432 b x e
  have hspec:=(Classical.choose_spec (actualOldOrdinaryStationarySameLiftFaceRoster432 p q (actualOldOrdinaryStationaryRootSameLift432 b x e))).2
  have hn:hs.length≤36*(1+D)^2:=by
    calc
      _≤(p.length+2*q.length)^2:=hspec.1
      _≤(6*(1+D))^2:=Nat.pow_le_pow_left (by omega) _
      _=_:=by ring
  have hstem:∀h∈hs,h.stem.length≤6*D+8∧|h.sign|≤1:=by
    intro h hh
    have hh':=hspec.2 h hh
    exact ⟨by omega,hh'.2⟩
  have hW:=actualOldOrdinaryStationaryFaceRosterWeightBound432 a ha hs (6*D+8) hstem
  change actualOldOrdinaryStationaryFaceRosterWeight432 a hs≤_
  calc
    _≤(hs.length:ℝ)*Real.exp (a*(6*D+8:ℕ)):=hW
    _≤(36*(1+(D:ℝ))^2)*Real.exp (a*(6*D+8:ℕ)):=mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _=_:=by push_cast;rw [show a*(6*(D:ℝ)+8)=8*a+6*a*D by ring,Real.exp_add];ring
theorem actualOldOrdinaryStationaryRootHitsWeightNonneg432(a:ℝ)(hs:List ActualOldOrdinaryStationaryFaceHit432):0≤actualOldOrdinaryStationaryFaceRosterWeight432 a hs:=by
  induction hs with
  | nil=>simp [actualOldOrdinaryStationaryFaceRosterWeight432]
  | cons h hs ih=>unfold actualOldOrdinaryStationaryFaceRosterWeight432 at ih ⊢;simp only [List.map_cons,List.sum_cons];exact add_nonneg (by positivity) ih
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootHitsEval432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryFaceRosterWeightBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootHitsLiftWeight432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootHitsWeightNonneg432
