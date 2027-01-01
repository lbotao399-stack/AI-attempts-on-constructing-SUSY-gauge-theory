import B7ActualOldSelectedAffineNativeChartTotal432
import OriginalActualRepairMarkComponents851
import ActualOldSignedPhysicalMidpointWindowCovariance432

/-! Actual native old fine face potential and complete
stored-route geometric diameter. Ordered signed route
reads include predecessor and both endpoints; no value
inspection. Same actual H signed midpoint isometry.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeH2OwnerJoin851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualRepairMarkComponents851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeSignedStepRadius432(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(s:Step):
    nativeSupDist (toNativeSite x) (toNativeSite (stepEnd x s))≤1:=by
  cases s with
  | inl j=>exact storedStepDist x j
  | inr j=>
    have h:=storedStepDist (retreat x j) j
    rw [advance_retreat,nativeSupSymm] at h
    exact h

theorem actualOldNativeEndRouteRadius432(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step):
    nativeSupDist (toNativeSite x) (toNativeSite (endSigned x p))≤p.length:=by
  induction p generalizing x with
  | nil=>simp [endSigned,nativeSupSelf]
  | cons s p ih=>
    have h:=nativeSupTriangle (toNativeSite x) (toNativeSite (stepEnd x s))
      (toNativeSite (endSigned (stepEnd x s) p))
    have h1:=actualOldNativeSignedStepRadius432 x s
    have h2:=ih (stepEnd x s)
    simp only [endSigned,List.length_cons]
    omega

/-- The actual route read at a reverse signed step includes
the stored predecessor, so both stored endpoints are on
the route. Bound the full true ordered read, not only end. -/
theorem actualOldNativeRouteStoredReadRadius432(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p:List Step)(e:Link n)
    (he:e∈routeStoredLinks x p):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤p.length∧
    nativeSupDist (toNativeSite x) (toNativeSite (advance e.1 e.2))≤p.length:=by
  induction p generalizing x with
  | nil=>simp [routeStoredLinks] at he
  | cons s p ih=>
    rcases List.mem_cons.mp (show e∈routeStoredLink x s::routeStoredLinks (stepEnd x s) p from he) with h|h
    · subst e
      cases s with
      | inl j=>
        simp only [routeStoredLink,nativeSupSelf,List.length_cons]
        exact ⟨by omega,(storedStepDist x j).trans (by omega)⟩
      | inr j=>
        simp only [routeStoredLink,advance_retreat,nativeSupSelf,List.length_cons]
        exact ⟨(actualOldNativeSignedStepRadius432 x (.inr j)).trans (by omega),by omega⟩
    · obtain ⟨h1,h2⟩:=ih (stepEnd x s) h
      have h0:=actualOldNativeSignedStepRadius432 x s
      have h3:=nativeSupTriangle (toNativeSite x) (toNativeSite (stepEnd x s)) (toNativeSite e.1)
      have h4:=nativeSupTriangle (toNativeSite x) (toNativeSite (stepEnd x s))
        (toNativeSite (advance e.1 e.2))
      simp only [List.length_cons]
      exact ⟨by omega,by omega⟩

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩

theorem actualOldFinePotentialReferenceBaseRadius432(cut:ℕ)(f:RegisteredFace N.val)
    (e:Link N.val)(he:e∈actualOldOrdinaryReferenceFinePotential432 cut f):
    nativeSupDist (toNativeSite f.1) (toNativeSite e.1)≤cut+4:=by
  classical
  obtain ⟨g,hg,he⟩:=Finset.mem_biUnion.mp he
  have hg0:nativeSupDist (toNativeSite f.1) (toNativeSite g.1)≤cut:=by
    rcases Finset.mem_insert.mp hg with h|h
    · subst g;simp [nativeSupSelf]
    · obtain ⟨z,hp,heq⟩:=(Finset.mem_filter.mp h).2
      rw [←heq]
      exact (actualOldNativeEndRouteRadius432 f.1 _).trans hp
  have hr:=actualOldNativeRouteStoredReadRadius432 g.1
    (nativeSelectedFaceRoute (orderedFaceAxis g.2 0) (orderedFaceAxis g.2 1)) e
    (List.mem_toFinset.mp he)
  have htri:=nativeSupTriangle (toNativeSite f.1) (toNativeSite g.1) (toNativeSite e.1)
  have h4:(nativeSelectedFaceRoute (orderedFaceAxis g.2 0) (orderedFaceAxis g.2 1)).length=4:=rfl
  rw [h4] at hr
  omega

/-- Doubled midpoint distance from two actual native base
vertices using true torus lift witness. Orientation offsets
0/1 give the one-unit midpoint correction. -/
theorem actualOldMidpointRadiusFromBase432(e q:Link N.val)(b:ℕ)
    (hb:nativeSupDist (toNativeSite e.1) (toNativeSite q.1)≤b):
    nativeSupDist (actualOldOrdinaryMidpoint432 N e) (actualOldOrdinaryMidpoint432 N q)≤2*b+1:=by
  classical
  obtain ⟨r,hr,habs⟩:=nativeSupSpec (toNativeSite e.1) (toNativeSite q.1)
  apply Nat.find_min' (existsRadius _ _)
  let r':Index:=fun i=>2*r i+(if i=q.2 then 1 else 0)-(if i=e.2 then 1 else 0)
  refine ⟨r',?_,?_⟩
  · funext i
    let v:ℤ:=(coord e.1 i).val
    have hv:toNativeSite e.1 i=(v:ZMod N.val):=by simp [toNativeSite,v]
    have hq:toNativeSite q.1 i=((v+r i:ℤ):ZMod N.val):=by
      have h:=congrFun hr i
      simpa [torusShift,hv] using h.symm
    unfold torusShift
    rw [actualOldMidpointLiftCoord432 e i v hv,actualOldMidpointLiftCoord432 q i (v+r i) hq]
    unfold r'
    push_cast
    ring
  · intro i
    have h:=abs_le.mp ((habs i).trans (by exact_mod_cast hb))
    apply abs_le.mpr
    by_cases h1:i=q.2 <;> by_cases h2:i=e.2 <;> simp [r',h1,h2] <;> omega

theorem actualOldFinePotentialPhysicalDiameter432(cutF:Paper.Lattice N)
    (h:ActualFirstSignedChannel432)(cut:ℕ)(f:RegisteredFace N.val)
    (e q:Link N.val)
    (he:e∈actualOldOrdinaryPhysicalFinePotential432 cutF h cut f)
    (hq:q∈actualOldOrdinaryPhysicalFinePotential432 cutF h cut f):
    nativeSupDist (actualOldOrdinaryMidpoint432 N e) (actualOldOrdinaryMidpoint432 N q)≤4*(cut+4)+1:=by
  classical
  obtain ⟨e0,he0,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨q0,hq0,rfl⟩:=Finset.mem_image.mp hq
  rw [actualOldSignedPhysicalMidpointDist432]
  have h1:=actualOldFinePotentialReferenceBaseRadius432 cut f e0 he0
  have h2:=actualOldFinePotentialReferenceBaseRadius432 cut f q0 hq0
  have ht:=nativeSupTriangle (toNativeSite e0.1) (toNativeSite f.1) (toNativeSite q0.1)
  rw [nativeSupSymm (toNativeSite e0.1) (toNativeSite f.1)] at ht
  have hb:nativeSupDist (toNativeSite e0.1) (toNativeSite q0.1)≤2*(cut+4):=by omega
  exact (actualOldMidpointRadiusFromBase432 e0 q0 _ hb).trans (by omega)

end
end Step17Source.Occupied.Marked
