import Step05ActualOriginalPeriodicColorCenters432

/-! Read locality of the literal original center color recursion.
All rejected points and color reads in the potential ball are retained;
no independent resampling or Borel derivative. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualNativeH2OwnerJoin851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem actualSupDistSelfZero432 (x:Site n):nativeSupDist x x=0:=by
  apply Nat.eq_zero_of_le_zero
  apply Nat.find_min' (existsRadius x x)
  exact ⟨0,by funext j;simp [torusShift],by intro j;simp⟩

/-- The exact normalized physical ξ code has no reads outside the
original finite C(v,z) and A(w) arrays. Equality of every such
entry includes central orientation and all negative candidates. -/
theorem actualOriginalColorOfCompleteRead432 (r:ℕ)
    (a a':DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x:Index)
    (hc:∀(v:RecordDisplacement (384*r))(z:RecordBall (384*r)),
      finiteColorRead (384*r) (actualColorLift (384*r) a.1) x v z=
      finiteColorRead (384*r) (actualColorLift (384*r) a'.1) x v z)
    (hA:∀w:RecordBall (384^2*r),
      finiteAuxRead 384 (384^2*r) (actualAuxLift a.2) x w=
      finiteAuxRead 384 (384^2*r) (actualAuxLift a'.2) x w):
    actualOriginalInstructionColor432 r a x=actualOriginalInstructionColor432 r a' x:=by
  have h0:actualInstructionCentralMark432 r a x=actualInstructionCentralMark432 r a' x:=
    hA _
  unfold actualOriginalInstructionColor432
  congr 1
  unfold actualNormalizedInstructionRecord432
  dsimp only
  rw [h0]
  congr 1
  · funext v z;exact hc _ _
  · funext w;rw [hA]

/-- Center membership at step k depends only on actual colors in
radius k H, with all rejected tests still retained. Proof uses
true native torus triangle and previous step membership only. -/
theorem actualGreedyCenterLocal432 (cc cc':Site n→ℕ)(H:ℕ):
    ∀k x,(∀y:Site n,nativeSupDist x y≤k*H→cc y=cc' y)→
      (x∈actualColorGreedyCenters432 cc H k↔
        x∈actualColorGreedyCenters432 cc' H k):=by
  classical
  intro k
  induction k with
  | zero =>simp [actualColorGreedyCenters432]
  | succ k ih =>
    intro x hc
    have hx:cc x=cc' x:=hc x (by simp [actualSupDistSelfZero432])
    have old:∀y:Site n,nativeSupDist x y≤H→
      (y∈actualColorGreedyCenters432 cc H k↔
        y∈actualColorGreedyCenters432 cc' H k):=by
      intro y hy
      apply ih y
      intro z hz
      apply hc z
      exact (nativeSupTriangle x y z).trans (by
        rw [Nat.succ_mul]
        omega)
    have test:(∀y∈actualColorGreedyCenters432 cc H k,H<nativeSupDist x y)↔
      (∀y∈actualColorGreedyCenters432 cc' H k,H<nativeSupDist x y):=by
      constructor
      · intro h y hy
        by_contra! hh
        exact (not_lt_of_ge hh) (h y ((old y hh).mpr hy))
      · intro h y hy
        by_contra! hh
        exact (not_lt_of_ge hh) (h y ((old y hh).mp hy))
    have hself:=old x (by simp [actualSupDistSelfZero432])
    simp only [actualColorGreedyCenters432,Finset.mem_union,Finset.mem_filter,
      Finset.mem_univ,true_and]
    rw [hself,hx,test]

/-- Complete declared original center read roster in an actual
physical window: one test record per center, including rejected
center candidates. Coordinate reads use their true index arguments,
the scaled auxiliary grid is not replaced by coarse center labels. -/
abbrev ActualPhysicalColorRead432 (r:ℕ):Type:=
  Site n×RecordDisplacement (384*r)×RecordBall (384*r)
abbrev ActualPhysicalAuxRead432 (r:ℕ):Type:=
  Site n×RecordBall (384^2*r)

def actualCenterColorReadRoster432 (r D:ℕ)(x:Site n):
    Finset (ActualPhysicalColorRead432 (n:=n) r):=by
  classical
  exact (actualSiteBall D x).product Finset.univ

def actualCenterAuxReadRoster432 (r D:ℕ)(x:Site n):
    Finset (ActualPhysicalAuxRead432 (n:=n) r):=by
  classical
  exact (actualSiteBall D x).product Finset.univ

def actualCenterColorReadValue432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (q:ActualPhysicalColorRead432 (n:=n) r):Fin 4:=
  finiteColorRead (384*r) (actualColorLift (384*r) a.1) (actualSiteLift432 q.1)
    q.2.1 q.2.2

def actualCenterAuxReadValue432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (q:ActualPhysicalAuxRead432 (n:=n) r):PhysicalSignedTagGroup:=
  finiteAuxRead 384 (384^2*r) (actualAuxLift a.2) (actualSiteLift432 q.1) q.2

theorem actualCenterPhysicalRosterLocal432 (r H:ℕ)
    (a a':DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x:Site n)
    (hC:∀q∈actualCenterColorReadRoster432 r
      (Fintype.card (ActualNormalizedInstructionRecord432 r)*H) x,
        actualCenterColorReadValue432 r a q=actualCenterColorReadValue432 r a' q)
    (hA:∀q∈actualCenterAuxReadRoster432 r
      (Fintype.card (ActualNormalizedInstructionRecord432 r)*H) x,
        actualCenterAuxReadValue432 r a q=actualCenterAuxReadValue432 r a' q):
    x∈actualOriginalCenters432 r H a↔x∈actualOriginalCenters432 r H a':=by
  classical
  unfold actualOriginalCenters432
  apply actualGreedyCenterLocal432
  intro y hy
  have hY:=distInBall _ x y hy
  unfold actualOriginalTorusColor432
  congr 1
  apply actualOriginalColorOfCompleteRead432
  · intro v z
    exact hC (y,v,z) (Finset.mem_product.mpr ⟨hY,Finset.mem_univ _⟩)
  · intro w
    exact hA (y,w) (Finset.mem_product.mpr ⟨hY,Finset.mem_univ _⟩)

#print axioms actualGreedyCenterLocal432
#print axioms actualCenterPhysicalRosterLocal432
end
end XuGap.ActualRepairInstructionOrbit851
