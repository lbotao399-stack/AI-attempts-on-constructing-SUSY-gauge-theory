import Step05ActualFirstSignedIdentityBoxTransport432
import Step05ActualFirstSignedPhysicalParentRadius432
import ActualOldSignedPhysicalBoxReindex432

/-! Original physical identity Box transported to signed channel.
Actual typed raw fine/soft bond physical incident anchors,
not a claim hard parent commutes with signed reflection. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "P" => compoundNativeParent N M L cutN
variable (h:ActualFirstSignedChannel432)
local notation "ef" => actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h
local notation "ec" => actualOldSignedNativeFaceEquiv432 cutOut h
local notation "eb" => actualFirstSignedNoiseNativeEquiv432 M cutOut h
local notation "AnchorF" => actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h
local notation "AnchorC" => fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1
local notation "AnchorB" => fun b:RB=>actualOldSignedCoarseAnchor432 cutOut h b.1

theorem actualFirstPhysicalFineIncidentParentDistance432(x:Paper.Lattice(N*2))(i j:Fin 4)
    (y:NativeSite M.val)(hy:y∈firstFineIncident N M L cutN (x,i,j)):
    dist (P x) y≤2:=by
  simp only [firstFineIncident,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with h|h|h|h
  · rw [h,dist_self];norm_num
  · rw [h]
    exact (actualFirstPhysicalParentStepRadius432 L cutF cutN hNM x i).trans (by norm_num)
  · rw [h]
    exact (actualFirstPhysicalParentStepRadius432 L cutF cutN hNM x j).trans (by norm_num)
  · rw [h]
    linarith [dist_triangle (P x) (P (x+Paper.unitStep i)) (P (x+Paper.unitStep i+Paper.unitStep j)),
      actualFirstPhysicalParentStepRadius432 L cutF cutN hNM x i,
      actualFirstPhysicalParentStepRadius432 L cutF cutN hNM (x+Paper.unitStep i) j]

theorem actualFirstSignedTransportedRawBoxOwnerRadius432(K:ℕ)(q:C)(p:RF)
    (hp:p∈actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h
      (actualFirstRegisteredRawTiledBox432 N M cutF cutN L K) q):
    dist (AnchorF p) (AnchorC q)≤(K:ℝ)+4:=by
  classical
  have he:= (actualFirstSignedIdentityFineBoxMem432 N M cutF cutN cutOut h
    (actualFirstRegisteredRawTiledBox432 N M cutF cutN L K) q p).mp hp
  obtain ⟨z,hz,ht⟩:=Finset.mem_image.mp he
  let y:=P (siteEquiv (N*2) cutF (ef p).1)
  have h1:dist y (AnchorF p)≤2:=actualFirstPhysicalFineIncidentParentDistance432 N M L cutF cutN hNM
    (siteEquiv (N*2) cutF (ef p).1) (orderedFaceAxis (ef p).2 0)
    (orderedFaceAxis (ef p).2 1) _ (actualFirstRawSignedAnchorIncident432 N M L cutN cutF (cutN+1) h p)
  have hy:y=nativeCenteredParent (m:=M.val) L z.1.1:=by
    dsimp [y]
    rw [←ht,compoundNativeParent,actualFirstRawMIDTileParent432,Equiv.symm_apply_apply]
  have h2:dist y (toNativeSite (ec q).1)≤(K:ℝ):=by
    rw [hy]
    change (nativeSupDist (nativeCenteredParent (m:=M.val) L z.1.1)
      (toNativeSite (ec q).1):ℝ)≤K
    exact_mod_cast (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
  have h3:dist (AnchorC q) (toNativeSite (ec q).1)≤2:=by
    exact_mod_cast actualOldSignedFaceLowerDistance432 cutOut h q
  linarith [dist_triangle (AnchorF p) y (toNativeSite (ec q).1),
    dist_triangle (AnchorF p) (toNativeSite (ec q).1) (AnchorC q),dist_comm y (AnchorF p),
    dist_comm (AnchorC q) (toNativeSite (ec q).1)]

theorem actualFirstSignedTransportedNoiseBoxOwnerRadius432(q:C)(b:RB)
    (hb:b∈actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432 q):
    dist (AnchorB b) (AnchorC q)≤4:=by
  have hm:eb b∈actualOldCoarseBoundarySet432 (ec q):=
    (actualFirstSignedIdentityNoiseBoxMem432 M cutOut h actualOldCoarseBoundarySet432 q b).mp hb
  have h1:dist (toNativeSite (eb b).1) (AnchorB b)≤1:=by
    have hi:=actualFirstSignedNoiseAnchorIncident432 M cutOut h b
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hi|hi
    · rw [hi,dist_self];norm_num
    · rw [hi]
      exact actualFirstNativeAdvanceDistance432 _ _
  have h2:dist (toNativeSite (eb b).1) (toNativeSite (ec q).1)≤1:=by
    exact_mod_cast actualOldRegisteredBoundaryNear432 (ec q) (eb b) hm
  have h3:dist (AnchorC q) (toNativeSite (ec q).1)≤2:=by
    exact_mod_cast actualOldSignedFaceLowerDistance432 cutOut h q
  linarith [dist_triangle (AnchorB b) (toNativeSite (eb b).1) (toNativeSite (ec q).1),
    dist_triangle (AnchorB b) (toNativeSite (ec q).1) (AnchorC q),
    dist_comm (toNativeSite (eb b).1) (AnchorB b),dist_comm (AnchorC q) (toNativeSite (ec q).1)]

/-- Identity physical H1 corner of the transported coarse face,
relative to actual signed oriented output owner anchor. -/
theorem actualFirstSignedBoxH1CornerRadius432(q:C)(j:Fin 4):
    dist (toNativeSite (actualOldCoarseBoundaryVertex432 (ec q) j)) (AnchorC q)≤4:=by
  have hi:actualOldCoarseBoundaryVertex432 (ec q) j∈actualOldPhysicalRegisteredFaceIncident432 (ec q):=by
    fin_cases j <;> simp [actualOldCoarseBoundaryVertex432,actualOldPhysicalRegisteredFaceIncident432]
  have h1:=actualOldPhysicalFaceIncidentDistance432 (ec q) _ hi
  have h2:dist (AnchorC q) (toNativeSite (ec q).1)≤2:=by
    exact_mod_cast actualOldSignedFaceLowerDistance432 cutOut h q
  linarith [dist_triangle (toNativeSite (actualOldCoarseBoundaryVertex432 (ec q) j))
    (toNativeSite (ec q).1) (AnchorC q),
    dist_comm (toNativeSite (ec q).1) (toNativeSite (actualOldCoarseBoundaryVertex432 (ec q) j)),
    dist_comm (AnchorC q) (toNativeSite (ec q).1)]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedTransportedRawBoxOwnerRadius432
