import Step05ActualOriginalPhysicalBoundaryMesh432

/-! Unique actual standard lift of every true physical cell vertex
and both endpoints of any true stored closure edge. This binds the
finite cone on lifted Index to the actual physical Config/Frames. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualReplicaPlaquette851 ActualGeneratedSeedGeometry851
  ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n] {H:ℕ}

theorem actualPhysicalMeshRoundTrip432 (x:ActualFiniteSU2OverlapU01.Site n):
    actualPhysicalMeshSite432 (n:=n) (actualSiteLift432 (toNativeSite x))=x:=by
  unfold actualPhysicalMeshSite432
  rw [actualSiteLiftProjection432,actualFromToSite432]

theorem actualPhysicalMeshShift432 (x k:Index):
    actualPhysicalMeshSite432 (n:=n) (x+periodShiftVector432 n k)=actualPhysicalMeshSite432 x:=by
  unfold actualPhysicalMeshSite432
  congr 1
  funext j
  simp [nativeDisplacement,periodShiftVector432,Pi.add_apply,Int.cast_add,Int.cast_mul]

theorem actualPhysicalClosureVertexLiftExists432 (P:PeriodicRect432 n H)
    (x:ActualFiniteSU2OverlapU01.Site n)
    (hx:periodicRectContains432 P (actualPhysicalVertexPoint432 x)):
    ∃y:Index,integralContains432 (standardRectLift432 P) y∧
      actualPhysicalMeshSite432 (n:=n) y=x:=by
  obtain ⟨k,hk⟩:=hx
  let X:=actualSiteLift432 (toNativeSite x)
  let T:=periodShiftVector432 n k
  let y:=X-T
  have hy:integralContains432 (standardRectLift432 P) y:=by
    intro j
    have h:=hk j
    change (((standardRectLift432 P).lo j+T j:ℤ):ℚ)≤(X j:ℚ)∧
      (X j:ℚ)≤(((standardRectLift432 P).hi j+T j:ℤ):ℚ) at h
    have hL:(standardRectLift432 P).lo j+T j≤X j:=by exact_mod_cast h.1
    have hU:X j≤(standardRectLift432 P).hi j+T j:=by exact_mod_cast h.2
    exact ⟨by change _≤X j-T j;omega,by change X j-T j≤_;omega⟩
  refine ⟨y,hy,?_⟩
  have he:y+T=X:=by dsimp [y];abel
  rw [←actualPhysicalMeshShift432 (n:=n) y k,show y+periodShiftVector432 n k=X from he]
  exact actualPhysicalMeshRoundTrip432 x

def actualPhysicalClosureVertexLift432 (P:PeriodicRect432 n H)
    (x:ActualFiniteSU2OverlapU01.Site n)
    (hx:periodicRectContains432 P (actualPhysicalVertexPoint432 x)):Index:=
  Classical.choose (actualPhysicalClosureVertexLiftExists432 P x hx)

theorem actualPhysicalClosureVertexLiftSpec432(P:PeriodicRect432 n H)
    (x:ActualFiniteSU2OverlapU01.Site n)
    (hx:periodicRectContains432 P (actualPhysicalVertexPoint432 x)):
    integralContains432 (standardRectLift432 P) (actualPhysicalClosureVertexLift432 P x hx)∧
      actualPhysicalMeshSite432 (n:=n) (actualPhysicalClosureVertexLift432 P x hx)=x:=
  Classical.choose_spec (actualPhysicalClosureVertexLiftExists432 P x hx)

theorem actualPhysicalClosureVertexLiftUnique432(P:PeriodicRect432 n H)(hlarge:8*H<n)
    (x:ActualFiniteSU2OverlapU01.Site n)
    (hx:periodicRectContains432 P (actualPhysicalVertexPoint432 x))
    (y:Index)(hy:integralContains432 (standardRectLift432 P) y)
    (he:actualPhysicalMeshSite432 (n:=n) y=x):
    actualPhysicalClosureVertexLift432 P x hx=y:=by
  obtain ⟨hI,hX⟩:=actualPhysicalClosureVertexLiftSpec432 P x hx
  exact actualPhysicalMeshSiteInjective432 P hlarge _ _ hI hy (hX.trans he.symm)

/-- Every physical stored closure edge has a lifted predecessor
and its actual positive unit successor in exactly the standard
rectangle. Use its true midpoint's meeting lift, not separately
chosen unrelated endpoint lifts. -/
theorem actualPhysicalStoredEdgeLift432(P:PeriodicRect432 n H)
    (e:ActualFiniteSU2OverlapU01.Link n)
    (he:periodicRectContains432 P (actualStoredLinkMid432 e)):
    ∃y:Index,integralContains432 (standardRectLift432 P) y∧
      integralContains432 (standardRectLift432 P) (y+actualAxisUnit432 e.2)∧
      actualPhysicalMeshSite432 (n:=n) y=e.1∧
      actualPhysicalMeshSite432 (n:=n) (y+actualAxisUnit432 e.2)=
        ActualFiniteSU2OverlapU01.advance e.1 e.2:=by
  obtain ⟨k,hk⟩:=he
  let X:=actualSiteLift432 (toNativeSite e.1)
  let T:=periodShiftVector432 n k
  let y:=X-T
  have hmid:contains (standardRectLift432 P) (actualLiftedLinkMid432 y e.2):=by
    intro j
    have h:=hk j
    change (((standardRectLift432 P).lo j+T j:ℤ):ℚ)≤
      (X j:ℚ)+(actualAxisUnit432 e.2 j:ℚ)/2∧
      (X j:ℚ)+(actualAxisUnit432 e.2 j:ℚ)/2≤
        (((standardRectLift432 P).hi j+T j:ℤ):ℚ) at h
    simp [actualLiftedLinkMid432,y,Pi.sub_apply,Int.cast_sub,Int.cast_add] at h ⊢
    constructor <;> linarith
  obtain ⟨hy,hy'⟩:=actualLiftedLinkWhole432 _ y e.2 hmid
  have hround:actualPhysicalMeshSite432 (n:=n) y=e.1:=by
    have hh:y+T=X:=by dsimp [y];abel
    rw [←actualPhysicalMeshShift432 (n:=n) y k,show y+periodShiftVector432 n k=X from hh]
    exact actualPhysicalMeshRoundTrip432 e.1
  refine ⟨y,?_,?_,hround,?_⟩
  · intro j;exact ⟨by exact_mod_cast (hy j).1,by exact_mod_cast (hy j).2⟩
  · intro j;exact ⟨by exact_mod_cast (hy' j).1,by exact_mod_cast (hy' j).2⟩
  · rw [actualPhysicalMeshAdvance432,hround]

def actualPhysicalRatioExtension432(P:PeriodicRect432 n H)(R:Index→SU2)
    (x:ActualFiniteSU2OverlapU01.Site n):SU2:=by
  classical
  exact if hx:periodicRectContains432 P (actualPhysicalVertexPoint432 x)
    then R (actualPhysicalClosureVertexLift432 P x hx) else 1

theorem actualPhysicalRatioExtensionOnMesh432(P:PeriodicRect432 n H)(hlarge:8*H<n)
    (R:Index→SU2)(y:Index)(hy:integralContains432 (standardRectLift432 P) y):
    actualPhysicalRatioExtension432 P R (actualPhysicalMeshSite432 (n:=n) y)=R y:=by
  have hx:=actualPhysicalMeshContains432 P y hy
  unfold actualPhysicalRatioExtension432
  rw [dif_pos hx,actualPhysicalClosureVertexLiftUnique432 P hlarge _ hx y hy rfl]

#print axioms actualPhysicalStoredEdgeLift432
#print axioms actualPhysicalRatioExtensionOnMesh432
end
end XuGap.ActualRepairRectCuts432
