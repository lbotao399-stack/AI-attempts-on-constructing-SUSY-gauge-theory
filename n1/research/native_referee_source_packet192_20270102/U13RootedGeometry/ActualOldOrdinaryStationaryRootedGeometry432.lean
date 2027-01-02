import ActualOldOrdinaryOriginalStationaryShortestRoute432
import ActualOldOrdinaryEndShellMoment432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
local instance : BEq Step := instBEqOfDecidableEq
theorem actualOldOrdinaryStationarySignedNetLength432(p:List Step)(i:Fin 4): |signedNet p i|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:=List.count_le_length (a:=(Sum.inl i : Step)) (l:=p)
  have hm:=List.count_le_length (a:=(Sum.inr i : Step)) (l:=p)
  have hp':(p.count (.inl i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hp
  have hm':(p.count (.inr i):ℤ)≤(p.length:ℤ):=by exact_mod_cast hm
  have hp0:0≤(p.count (.inl i):ℤ):=by positivity
  have hm0:0≤(p.count (.inr i):ℤ):=by positivity
  exact abs_le.mpr ⟨by omega,by omega⟩
theorem actualOldOrdinaryStationaryLiftEndpointAdvance432(x:Site N)(d:LiftVector)(j:Fin 4):
    endSigned x (canonicalRoute (d+Pi.single j 1))=advance (endSigned x (canonicalRoute d)) j:=by
  have h:toNativeSite (endSigned x (canonicalRoute (d+Pi.single j 1)))=toNativeSite (advance (endSigned x (canonicalRoute d)) j):=by
    funext i
    change actualOldNativeCoord432 (endSigned x (canonicalRoute (d+Pi.single j 1))) i=actualOldNativeCoord432 (advance (endSigned x (canonicalRoute d)) j) i
    rw [actualOldNativeCoordEndSigned432,canonicalRoute_net,actualOldNativeCoordAdvance432,actualOldNativeCoordEndSigned432,canonicalRoute_net]
    by_cases hi:j=i <;> simp [Pi.single_apply,hi,Ne.symm,Int.cast_add] <;> ring
  have hh:=congrArg fromNativeSite h
  simpa only [actualOldOrdinaryOriginalTupleFromTo432] using hh
theorem actualOldOrdinaryShortestRouteLiftLength432(b:Fin 4→Bool)(x:Site N)(z:LiftVector):
    (actualOldOrdinaryStationaryShortestRoute432 b x (endSigned x (canonicalRoute z))).length≤actualOrdinaryEllCoverLength432 z:=by
  unfold actualOldOrdinaryStationaryShortestRoute432
  rw [canonicalRoute_length]
  unfold actualOrdinaryEllCoverLength432
  apply Finset.sum_le_sum;intro i _
  have hz:(z i:ZMod N)=actualOldNativeCoord432 (endSigned x (canonicalRoute z)) i-actualOldNativeCoord432 x i:=by rw [actualOldNativeCoordEndSigned432,canonicalRoute_net];ring
  have hm:=actualOldOrdinaryShortestTieMinimal432 _ _ (z i) (actualOldOrdinaryShortestDigitMember432 _ (b i)) hz
  change |actualOldOrdinaryStationaryShortestOffset432 b x (endSigned x (canonicalRoute z)) i|≤|z i| at hm
  rw [←Int.natCast_natAbs,←Int.natCast_natAbs] at hm
  exact_mod_cast hm
theorem actualOldOrdinaryStationaryRootLoopLiftLength432(b:Fin 4→Bool)(x:Site N)(d:LiftVector)(j:Fin 4):
    (actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) (endSigned x (canonicalRoute d),j)).length≤2*actualOrdinaryEllCoverLength432 d+2:=by
  have h0:=actualOldOrdinaryShortestRouteLiftLength432 b x d
  have h1:=actualOldOrdinaryShortestRouteLiftLength432 b x (d+Pi.single j 1)
  rw [actualOldOrdinaryStationaryLiftEndpointAdvance432] at h1
  have ht:=actualOldOrdinaryCoverLengthAdd432 d (Pi.single j 1)
  have hs:actualOrdinaryEllCoverLength432 (Pi.single j (1:ℤ))=1:=by
    unfold actualOrdinaryEllCoverLength432
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [Pi.single_apply,hi]
    · simp
  rw [hs] at ht
  unfold actualOldOrdinaryStationaryRootLoop432
  simp only [List.length_append,List.length_cons,List.length_nil,actualOldOrdinaryOriginalReverseLength432,Prod.fst,Prod.snd]
  omega
theorem actualOldOrdinaryStationaryWrouteLength432(b:Fin 4→Bool)(x:Site N)(e:Link N):
    (actualOldOrdinaryStationaryWroute432 b x e).length≤(actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) e).length:=by
  let p:=actualOldOrdinaryStationaryRootLoop432 (actualOldOrdinaryStationaryShortestRoute432 b x) e
  let q:=actualOldOrdinaryStationaryWroute432 b x e
  have hh:=actualOldOrdinaryStationaryRootSameLift432 b x e e.2
  have hnet:signedNet p e.2=signedNet q e.2:=by unfold p q signedNet;omega
  have hb:=actualOldOrdinaryStationarySignedNetLength432 p e.2
  rw [hnet] at hb
  dsimp [q,actualOldOrdinaryStationaryWroute432] at hb
  rw [axisRoute_net,if_pos rfl,←Int.natCast_natAbs] at hb
  unfold actualOldOrdinaryStationaryWroute432 axisRoute
  simp only [List.length_replicate]
  exact_mod_cast hb
theorem actualOldOrdinaryStationaryWindingScarce432(hN:1<N)(b:Fin 4→Bool)(x:Site N)(d:LiftVector)(j:Fin 4)
    (hw:actualOldOrdinaryStationaryWindingDigit432 b x (endSigned x (canonicalRoute d),j)≠0):
    N≤2*actualOrdinaryEllCoverLength432 d+2:=by
  let e:Link N:=(endSigned x (canonicalRoute d),j)
  have hq:=actualOldOrdinaryStationaryWrouteLength432 b x e
  have hqN:(actualOldOrdinaryStationaryWroute432 b x e).length=N:=by
    have h:= (actualOldOrdinaryStationaryWindingDigitCases432 hN b x e).resolve_left hw
    simp [actualOldOrdinaryStationaryWroute432,axisRoute,h]
  rw [hqN] at hq
  exact hq.trans (actualOldOrdinaryStationaryRootLoopLiftLength432 b x d j)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationarySignedNetLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryLiftEndpointAdvance432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShortestRouteLiftLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootLoopLiftLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryWrouteLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryWindingScarce432
