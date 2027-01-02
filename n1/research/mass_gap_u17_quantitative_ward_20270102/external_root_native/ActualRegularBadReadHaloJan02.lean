import ActualIntrinsicMandatoryIdentityFootprintJan02
import ActualIntrinsicSeedOwnerQueryJan02
import ActualOldNativeParentPathLipschitz432

/-! Exact actual full output Bad query halo. Source candidate:
the actual final joining-site and near-hit receipts from the
canonical local compiler instantiate the final receiver. No
native replay or E derivative claim. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCorrectedOwnerBoundaryReplayJan02
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y"=>NativeSite M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕Y)
variable (X:Input (n:=N.val)(m:=M.val)(F:=RegisteredFace N.val)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredComplement M.val))
variable (L:ℕ)(hNM:N.val=L*M.val)(r:ℝ)
local notation "sites"=>actualCorrectedPossibleSeedSitesJan02 X L (id:Y→Y)
local notation "bad" x=>(Sum.inr (Sum.inr x):RawSeed)
local notation "bd" x=>actualOwnerBoundaryQueryJan02 (actualPotentialFullOwnerAdjJan02 sites r) {bad x}

theorem actualRegularBadSiteSingletonJan02(x:Y):sites (bad x)={x}:=rfl

/-- Same native parent advance donor, specialized to L=1
on the literal coarse lattice. -/
theorem actualRegularCoarseAdvanceDistJan02(x:Site M.val)(i:Fin 4):
    dist (toNativeSite x) (toNativeSite (advance x i))≤1:=by
  have h0:∀z:Site M.val,nativeCenteredParent (m:=M.val) 1 z=toNativeSite z:=by
    intro z
    funext j
    simp [nativeCenteredParent,toNativeSite]
  have h:=actualOldNativeParentAdvanceDist432 (n:=M.val)(m:=M.val) 1 (by simp) x i
  simpa only [h0] using h

theorem actualRegularFineParentFaceNearJan02(p:RegisteredFace N.val)(x:Y)
    (hx:x∈physicalFineIncident X L p):
    dist (nativeCenteredParent L (X.fx p)) x≤2:=by
  simp only [physicalFineIncident,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h|h|h
  · subst x; simp [dist_self]
  · subst x
    exact (actualOldNativeParentAdvanceDist432 L hNM (X.fx p) (X.fμ p)).trans (by norm_num)
  · subst x
    exact (actualOldNativeParentAdvanceDist432 L hNM (X.fx p) (X.fν p)).trans (by norm_num)
  · subst x
    exact (dist_triangle _ (nativeCenteredParent L (advance (X.fx p) (X.fμ p))) _).trans
      (by linarith [actualOldNativeParentAdvanceDist432 L hNM (X.fx p) (X.fμ p),
        actualOldNativeParentAdvanceDist432 L hNM (advance (X.fx p) (X.fμ p)) (X.fν p)])

theorem actualRegularPhysicalSeedDiameterJan02(s:RawSeed)(x y:Y)
    (hx:x∈sites s)(hy:y∈sites s):dist x y≤4:=by
  rcases s with p|p|z
  · simp only [actualCorrectedPossibleSeedSitesJan02,Sum.elim_inl] at hx hy
    have h1:=actualRegularFineParentFaceNearJan02 X L hNM p x hx
    have h2:=actualRegularFineParentFaceNearJan02 X L hNM p y hy
    exact (dist_triangle _ (nativeCenteredParent L (X.fx p)) _).trans
      (by rw [dist_comm x]; linarith)
  · simp only [actualCorrectedPossibleSeedSitesJan02,Sum.elim_inr,Sum.elim_inl,
      physicalNoiseIncident,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with h|h <;> rcases hy with h'|h' <;> subst x <;> subst y
    · simp
    · exact (actualRegularCoarseAdvanceDistJan02 (X.bond p).1 (X.bond p).2).trans (by norm_num)
    · rw [dist_comm]
      exact (actualRegularCoarseAdvanceDistJan02 (X.bond p).1 (X.bond p).2).trans (by norm_num)
    · simp
  · simp [actualCorrectedPossibleSeedSitesJan02] at hx hy
    subst x; subst y; simp

/-- A true incident coarse face vertex is at most two
positive steps from its own original stored base. -/
theorem actualRegularFaceVertexNearJan02(p:RegisteredFace M.val)(x:Site M.val)
    (hx:x∈actualOldIncomingFaceVertices432 p):
    dist (toNativeSite p.1) (toNativeSite x)≤2:=by
  simp only [actualOldIncomingFaceVertices432,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h|h|h
  · subst x; simp
  · subst x
    exact (actualRegularCoarseAdvanceDistJan02 _ _).trans (by norm_num)
  · subst x
    exact (actualRegularCoarseAdvanceDistJan02 _ _).trans (by norm_num)
  · subst x
    exact (dist_triangle _ (toNativeSite (advance p.1 (orderedFaceAxis p.2 0))) _).trans
      (by linarith [actualRegularCoarseAdvanceDistJan02 p.1 (orderedFaceAxis p.2 0),
        actualRegularCoarseAdvanceDistJan02 (advance p.1 (orderedFaceAxis p.2 0)) (orderedFaceAxis p.2 1)])

/-- Keep both endpoints of every actual stored face link.
Reverse traversal does not generate any new site beyond the
two-step face hull. -/
theorem actualRegularFaceEndpointNearJan02(p:RegisteredFace M.val)(e:Link M.val)
    (he:e∈actualOldIncomingFaceLinks432 p)(x:Site M.val)
    (hx:x=e.1∨x=advance e.1 e.2):
    dist (toNativeSite p.1) (toNativeSite x)≤2:=by
  simp only [actualOldIncomingFaceLinks432,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with h|h|h|h <;> subst e
  all_goals rcases hx with h|h <;> subst x
  · simp
  · exact (actualRegularCoarseAdvanceDistJan02 _ _).trans (by norm_num)
  · exact (actualRegularCoarseAdvanceDistJan02 _ _).trans (by norm_num)
  · exact (dist_triangle _ (toNativeSite (advance p.1 (orderedFaceAxis p.2 0))) _).trans
      (by linarith [actualRegularCoarseAdvanceDistJan02 p.1 (orderedFaceAxis p.2 0),
        actualRegularCoarseAdvanceDistJan02 (advance p.1 (orderedFaceAxis p.2 0)) (orderedFaceAxis p.2 1)])
  · exact (actualRegularCoarseAdvanceDistJan02 _ _).trans (by norm_num)
  · exact (dist_triangle _ (toNativeSite (advance p.1 (orderedFaceAxis p.2 1))) _).trans
      (by linarith [actualRegularCoarseAdvanceDistJan02 p.1 (orderedFaceAxis p.2 1),
        actualRegularCoarseAdvanceDistJan02 (advance p.1 (orderedFaceAxis p.2 1)) (orderedFaceAxis p.2 0)])
  · simp
  · exact (actualRegularCoarseAdvanceDistJan02 _ _).trans (by norm_num)

/-- Literal boundary query is exactly self or one potential
H500-overlap neighbor. No recursive extra owner traversal. -/
theorem actualRegularBadBoundaryNearJan02(x:Y)(s:RawSeed)(hs:s∈bd x)
    (y:Y)(hy:y∈sites s)(hr:0≤r):dist x y≤1000*r+4:=by
  classical
  unfold actualOwnerBoundaryQueryJan02 at hs
  rcases Finset.mem_union.mp hs with h|h
  · rw [Finset.mem_singleton] at h
    subst s
    simp [actualCorrectedPossibleSeedSitesJan02] at hy
    subst y; simp; linarith
  · obtain ⟨t,ht,hAdj⟩:=(Finset.mem_filter.mp h).2
    rw [Finset.mem_singleton] at ht
    subst t
    obtain ⟨u,hu,v,hv,hd⟩:=actualPotentialOwnerAdjNearJan02 sites r (bad x) s hAdj
    simp [actualCorrectedPossibleSeedSitesJan02] at hu
    subst u
    exact (dist_triangle x v y).trans (by linarith
      [actualRegularPhysicalSeedDiameterJan02 X L hNM s v y hv hy])

/-- All held boundary Bad tests use actual incident coarse
faces, whose endpoints are at most four steps from the
queried site (conservative bound, sufficient here). -/
theorem actualRegularBadFlagEndpointDistJan02(q:Y)(y:Site M.val)
    (hy:y∈actualOldPhysicalLinkEndpoints432
      (actualOldIncomingFlagCompleteReads432 (fromNativeSite q))):
    dist q (toNativeSite y)≤4:=by
  classical
  unfold actualOldPhysicalLinkEndpoints432 at hy
  obtain ⟨e,he,hy⟩:=Finset.mem_biUnion.mp hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  unfold actualOldIncomingFlagCompleteReads432 at he
  obtain ⟨p,hp,he⟩:=Finset.mem_biUnion.mp he
  have hq:fromNativeSite q∈actualOldIncomingFaceVertices432 p:=(Finset.mem_filter.mp hp).2
  have h1:=actualRegularFaceVertexNearJan02 p (fromNativeSite q) hq
  have h2:=actualRegularFaceEndpointNearJan02 p e he y hy
  have hq0:toNativeSite (fromNativeSite q)=q:=by
    funext i
    exact fromNativeSiteCoord _ i
  rw [hq0] at h1
  have h1':dist q (toNativeSite p.1)≤2:=by rwa [dist_comm]
  exact (dist_triangle q (toNativeSite p.1) (toNativeSite y)).trans (by linarith [h1'])

/-- Exact per-Bad mandatory identity footprint. H500
and one potential boundary layer including all its held
flag endpoints, measured in original output sites. -/
theorem actualRegularBadIdentityFootprintHaloJan02(x y:Y)
    (hy:y∈actualIntrinsicMandatorySeedIdentityFootprintJan02 X L r (bad x))
    (hr:0≤r):dist x y≤1000*r+4:=by
  classical
  unfold actualIntrinsicMandatorySeedIdentityFootprintJan02 at hy
  rcases Finset.mem_union.mp hy with hy|hy
  · unfold originalFullSeedHalo851 at hy
    obtain ⟨z,hz,hd⟩:=(Finset.mem_filter.mp hy).2
    simp [actualCorrectedPossibleSeedSitesJan02] at hz
    subst z
    linarith
  · unfold actualIntrinsicRegionBoundaryFootprintJan02 at hy
    rcases Finset.mem_union.mp hy with hy|hy
    · unfold actualRegionQuerySupportJan02 at hy
      obtain ⟨s,hs,hy⟩:=Finset.mem_biUnion.mp hy
      exact actualRegularBadBoundaryNearJan02 X L hNM r x s hs y hy hr
    · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
      unfold actualOldPhysicalLinkEndpoints432 at hz
      obtain ⟨e,he,hz⟩:=Finset.mem_biUnion.mp hz
      unfold actualRegionQueryHeldJan02 at he
      obtain ⟨q,hq,he⟩:=Finset.mem_biUnion.mp he
      have hB:bad q∈bd x:=(Finset.mem_filter.mp hq).2
      have hdist:dist x q≤1000*r:=by
        unfold actualOwnerBoundaryQueryJan02 at hB
        rcases Finset.mem_union.mp hB with h|h
        · have hxy:q=x:=by simpa using h
          subst q; simp; linarith
        · obtain ⟨t,ht,ha⟩:=(Finset.mem_filter.mp h).2
          rw [Finset.mem_singleton] at ht
          subst t
          obtain ⟨a,ha,b,hb,hd⟩:=actualPotentialOwnerAdjNearJan02 sites r (bad x) (bad q) ha
          simp [actualCorrectedPossibleSeedSitesJan02] at ha hb
          subst a; subst b; exact hd
      have hZ:z∈actualOldPhysicalLinkEndpoints432
          (actualOldIncomingFlagCompleteReads432 (fromNativeSite q)):=
        Finset.mem_biUnion.mpr ⟨e,he,hz⟩
      exact (dist_triangle x q (toNativeSite z)).trans
        (by linarith [actualRegularBadFlagEndpointDistJan02 q z hZ])

/-- Final exact registry receiver. The current actual
canonical final joining-site theorem supplies hJoin;
its real optional near-hit theorem supplies hNear.
Only the declared identity-hit case can leave Xout. -/
theorem actualRegularBadReadHaloFromFinalRegistryJan02
    (Xout:Finset Y)(Join Near Q owners:Finset RawSeed)
    (hQ:Q=Join∪Near∪actualIntrinsicMandatoryIdentityHitQueryJan02 X L r Xout)
    (hJoin:∀s∈Join,sites s⊆Xout)
    (hNear:Near⊆actualIntrinsicMandatoryIdentityHitQueryJan02 X L r Xout)
    (hr:1≤r)(x:Y)
    (hx:x∈(actualIntrinsicSeedBitsFromOwnersJan02 Q owners).badRead):
    ∃y∈Xout,dist x y≤1004*r:=by
  have hx0:bad x∈Q:=(actualSeedBadPartMemJan02 Q x).mp hx
  rw [hQ] at hx0
  have he:bad x∈Join∨bad x∈actualIntrinsicMandatoryIdentityHitQueryJan02 X L r Xout:=by
    rcases Finset.mem_union.mp hx0 with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact Or.inl h
      · exact Or.inr (hNear h)
    · exact Or.inr h
  rcases he with hj|hh
  · exact ⟨x,hJoin _ hj (by simp [actualCorrectedPossibleSeedSitesJan02]),by simp; linarith⟩
  · obtain ⟨y,hy,hY⟩:=(actualIntrinsicMandatoryIdentityHitQueryMemJan02 X L r Xout (bad x)).mp hh
    exact ⟨y,hY,(actualRegularBadIdentityFootprintHaloJan02 X L hNM r x y hy (by linarith)).trans
      (by linarith)⟩

/-- In a truly regular activity every owned Bad site would
lie in its actual original mandatory identity footprint.
The exact original Bad∩Xout=empty guard then contradicts a
positive local Bad answer. This uses actual own-footprint
receipt, not an independent owner roster. -/
theorem actualRegularBadYesEmptyJan02
    (Xout BadSet:Finset Y)(Q owners:Finset RawSeed)
    (hOwn:∀s∈owners,actualIntrinsicMandatorySeedIdentityFootprintJan02 X L r s⊆Xout)
    (hBad:actualIntrinsicBadPresenceJan02 (actualIntrinsicSeedBitsFromOwnersJan02 Q owners) BadSet)
    (hReg:BadSet∩Xout=∅)(hr:0≤r):
    (actualIntrinsicSeedBitsFromOwnersJan02 Q owners).badYes=∅:=by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hs:bad x∈owners∩Q:=(actualSeedBadPartMemJan02 (owners∩Q) x).mp hx
  have hBx:x∈BadSet:=by
    unfold actualIntrinsicBadPresenceJan02 at hBad
    rw [←hBad] at hx
    exact (Finset.mem_inter.mp hx).1
  have hX:x∈Xout:=by
    apply hOwn _ (Finset.mem_inter.mp hs).1
    unfold actualIntrinsicMandatorySeedIdentityFootprintJan02
    apply Finset.mem_union_left
    unfold originalFullSeedHalo851
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,
      by simp [actualCorrectedPossibleSeedSitesJan02],by simp; linarith⟩
  have hc: x∈BadSet∩Xout:=Finset.mem_inter.mpr ⟨hBx,hX⟩
  rw [hReg] at hc
  exact Finset.notMem_empty _ hc

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRegularBadReadHaloFromFinalRegistryJan02
