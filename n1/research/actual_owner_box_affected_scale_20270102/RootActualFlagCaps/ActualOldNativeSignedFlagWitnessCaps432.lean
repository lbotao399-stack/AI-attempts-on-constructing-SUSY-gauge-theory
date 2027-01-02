import ActualOldNativeSignedPhysicalBoxCore432
import ActualOldNativeSignedFlagIncidenceOwn432
import OriginalActualFlagCoverFromBox851
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualFlagCoverFromBox851
noncomputable section
set_option maxHeartbeats 2000000
variable {N M : ℕ+}
local instance rootFlagCapN : NeZero N.val := ⟨N.ne_zero⟩
local instance rootFlagCapM : NeZero M.val := ⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "G"=>NativeSite M.val

theorem actualOldNativeSignedFlagIncidentCard432(h:H)(q:C):
    (actualOldNativeCoarseFaceIncident432 (actualOldNativeAffineRegisteredFaceEquiv432 h q)).card≤4:=by
  let f:C:=actualOldNativeAffineRegisteredFaceEquiv432 h q
  let a:G:=toNativeSite f.1
  let b:G:=toNativeSite (advance f.1 (orderedFaceAxis f.2 0))
  let c:G:=toNativeSite (advance f.1 (orderedFaceAxis f.2 1))
  let d:G:=toNativeSite (advance (advance f.1 (orderedFaceAxis f.2 0)) (orderedFaceAxis f.2 1))
  change ({a,b,c,d}:Finset G).card≤4
  have h1:=Finset.card_insert_le a ({b,c,d}:Finset G)
  have h2:=Finset.card_insert_le b ({c,d}:Finset G)
  have h3:=Finset.card_insert_le c ({d}:Finset G)
  rw [Finset.card_singleton] at h3
  omega

theorem actualOldNativeSignedFineBoxPreimageCard432(L R:ℕ)(h:H)(Ac:Finset C)(p:F):
    (Ac.filter (fun q=>p∈actualOldNativeSignedFineBox432 L R h q)).card≤6*(2*R+1)^4:=by
  classical
  let ec : C≃C := actualOldNativeAffineRegisteredFaceEquiv432 h
  let ef : F≃F := actualOldNativeAffineRegisteredFaceEquiv432 h
  let Q:=Ac.filter (fun q=>p∈actualOldNativeSignedFineBox432 L R h q)
  let Qp:Finset C:=Finset.univ.filter (fun q=>ef p∈actualOldNativeRegisteredFineBox432 L R q)
  have hsub:Q.map ec.toEmbedding⊆Qp:=by
    intro z hz
    obtain ⟨q,hq,he⟩:=Finset.mem_map.mp hz
    change ec q=z at he
    subst z
    have hp: p∈actualOldNativeSignedFineBox432 L R h q:=(Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(actualOwnerPullbackMem432 ef (actualOldNativeRegisteredFineBox432 L R (ec q)) p).mp hp⟩
  change Q.card≤_
  calc
    Q.card=(Q.map ec.toEmbedding).card:=by simp
    _≤Qp.card:=Finset.card_le_card hsub
    _≤_:=actualOldNativeRegisteredFineBoxColumnCard432 L R (ef p)

theorem actualOldNativeSignedNoiseBoxPreimageCard432(h:H)(Ac:Finset C)(b:B):
    (Ac.filter (fun q=>b∈actualOldNativeSignedNoiseBox432 h q)).card≤486:=by
  classical
  let ec:C≃C := actualOldNativeAffineRegisteredFaceEquiv432 h
  let eb:B≃B := actualOldNativeAffineSignedStoredEquiv432 h
  let Q:=Ac.filter (fun q=>b∈actualOldNativeSignedNoiseBox432 h q)
  let Qp:Finset C:=Finset.univ.filter (fun q=>eb b∈actualOldNativeCoarseBoundarySet432 q)
  have hsub:Q.map ec.toEmbedding⊆Qp:=by
    intro z hz
    obtain ⟨q,hq,he⟩:=Finset.mem_map.mp hz
    change ec q=z at he
    subst z
    have hb:b∈actualOldNativeSignedNoiseBox432 h q:=(Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(actualOwnerPullbackMem432 eb (actualOldNativeCoarseBoundarySet432 (ec q)) b).mp hb⟩
  change Q.card≤_
  calc
    Q.card=(Q.map ec.toEmbedding).card:=by simp
    _≤Qp.card:=Finset.card_le_card hsub
    _≤_:=actualOldNativeBoundaryColumnCard432 (eb b)

theorem actualOldNativeSignedFineFlagWitnessCard432(L R:ℕ)(h:H)(Ac:Finset C)(g:Finset G)(p:F):
    (actualFineFlagWitnesses g Ac (fun q=>actualOldNativeCoarseFaceIncident432 (actualOldNativeAffineRegisteredFaceEquiv432 h q)) (actualOldNativeSignedFineBox432 L R h) p).card≤4*(6*(2*R+1)^4):=by
  exact actualFineFlagWitnessCard g Ac _ _ p 4 (6*(2*R+1)^4)
    (fun q _=>actualOldNativeSignedFlagIncidentCard432 h q)
    (actualOldNativeSignedFineBoxPreimageCard432 L R h Ac p)

theorem actualOldNativeSignedNoiseFlagWitnessCard432(h:H)(Ac:Finset C)(g:Finset G)(b:B):
    (actualNoiseFlagWitnesses g Ac (fun q=>actualOldNativeCoarseFaceIncident432 (actualOldNativeAffineRegisteredFaceEquiv432 h q)) (actualOldNativeSignedNoiseBox432 h) b).card≤4*486:=by
  exact actualNoiseFlagWitnessCard g Ac _ _ b 4 486
    (fun q _=>actualOldNativeSignedFlagIncidentCard432 h q)
    (actualOldNativeSignedNoiseBoxPreimageCard432 h Ac b)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFlagIncidentCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineBoxPreimageCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseBoxPreimageCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedFineFlagWitnessCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedNoiseFlagWitnessCard432
