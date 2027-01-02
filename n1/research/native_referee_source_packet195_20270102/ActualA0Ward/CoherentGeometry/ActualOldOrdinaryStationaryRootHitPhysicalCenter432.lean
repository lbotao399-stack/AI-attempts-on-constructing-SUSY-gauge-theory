import ActualOldOrdinaryStationaryRootedHits432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
variable {N:ℕ}[NeZero N]
theorem actualOldOrdinaryStationaryRootHitStem432(b:Fin 4→Bool)(x:Site N)(d:LiftVector)(j:Fin 4)
    (h:ActualOldOrdinaryStationaryFaceHit432)(hh:h∈actualOldOrdinaryStationaryRootHits432 b x (endSigned x (canonicalRoute d),j)):
    h.stem.length≤6*actualOrdinaryEllCoverLength432 d+8 ∧ |h.sign|≤1:=by
  let e:Link N:=(endSigned x (canonicalRoute d),j)
  let D:=actualOrdinaryEllCoverLength432 d
  let p:=actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) e
  let q:=actualOldOrdinaryStationaryWroute432 b x e
  have hp:p.length≤2*D+2:=actualOldOrdinaryStationaryRootLoopLiftLength432 b x d j
  have hq:q.length≤p.length:=actualOldOrdinaryStationaryWrouteLength432 b x e
  have hs:=(Classical.choose_spec (actualOldOrdinaryStationarySameLiftFaceRoster432 p q (actualOldOrdinaryStationaryRootSameLift432 b x e))).2.2 h hh
  exact ⟨by omega,hs.2⟩
theorem actualOldOrdinaryStationaryRootHitPhysicalCenter432(b:Fin 4→Bool)(x:Site N)(d:LiftVector)(j:Fin 4)
    (h:ActualOldOrdinaryStationaryFaceHit432)(hh:h∈actualOldOrdinaryStationaryRootHits432 b x (endSigned x (canonicalRoute d),j)):
    let z:LiftVector:=signedNet h.stem
    (∀i:Fin 4,|z i|≤((6*actualOrdinaryEllCoverLength432 d+8:ℕ):ℤ)) ∧
    (∀i:Fin 4,actualOldNativeCoord432 (endSigned x h.stem) i=actualOldNativeCoord432 x i+(z i:ZMod N)):=by
  intro z
  constructor
  · intro i
    exact (actualOldOrdinaryStationarySignedNetLength432 h.stem i).trans (by exact_mod_cast (actualOldOrdinaryStationaryRootHitStem432 b x d j h hh).1)
  · intro i
    exact actualOldNativeCoordEndSigned432 x h.stem i
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootHitStem432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootHitPhysicalCenter432
