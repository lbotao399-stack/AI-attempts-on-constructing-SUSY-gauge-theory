import Step05ActualOriginalCenterPacking432
import Step05ActualOriginalPeriodicCellComplexBinding432

/-! Original radius history instantiated on actual proper-color
centers and exact finite packing proof; actual torus cube IDs and
unit cube cover. No synthetic radius or center. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualRepairRectCuts432
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem actualRadiusHistoryStable432 (r H C0 B:ℕ)(centers:Finset (Site n))
    (cc:Site n → ℕ)(k l:ℕ)(x:Site n)(hk:cc x<k)(hkl:k≤l):
    actualRadiusHistory432 r H C0 B centers cc l x=
      actualRadiusHistory432 r H C0 B centers cc k x:=by
  induction l with
  | zero =>omega
  | succ l ih =>
    by_cases he:k=l+1
    · rw [he]
    · have hkl':k≤l:=by omega
      have hne:cc x≠l:=by omega
      rw [actualRadiusHistory432,if_neg (fun h=>hne h.2)]
      exact ih hkl'

theorem actualRadiusHistoryChosen432 (r H C0 B K:ℕ)
    (centers:Finset (Site n))(cc:Site n → ℕ)(x:Site n)(hx:x∈centers)(hk:cc x<K):
    actualRadiusHistory432 r H C0 B centers cc K x=
      actualCandidateRadius432 H C0
        (actualFirstRadiusTrial432 r H C0 B centers cc
          (actualRadiusHistory432 r H C0 B centers cc (cc x)) x):=by
  rw [actualRadiusHistoryStable432 r H C0 B centers cc (cc x+1) K x (by omega) hk]
  rw [actualRadiusHistory432,if_pos ⟨hx,rfl⟩]

abbrev ActualOriginalCubeColors432 (H:ℕ):=ActualNormalizedInstructionRecord432 (1000*H)

def actualOriginalRadius432 (H C0:ℕ)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (x:Site n):ℕ:=
  actualRadiusHistory432 (1000*H) H C0 (4001^4)
    (actualOriginalCenters432 (1000*H) H a)
    (actualOriginalTorusColor432 (1000*H) a)
    (Fintype.card (ActualOriginalCubeColors432 H)) x

theorem actualOriginalRadiusValid432 (H C0:ℕ)(hH:0<H)(hC:0<C0)
    (hRoom:2*C0*(16*4001^4+1)≤H)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a)(x:Site n)
    (hx:x∈actualOriginalCenters432 (1000*H) H a):
    H+1≤actualOriginalRadius432 H C0 a x∧actualOriginalRadius432 H C0 a x≤2*H:=by
  classical
  let cc:=actualOriginalTorusColor432 (1000*H) a
  let C:=actualOriginalCenters432 (1000*H) H a
  let old:=actualRadiusHistory432 (1000*H) H C0 (4001^4) C cc (cc x)
  have hCount:(actualRadiusEarlier432 (1000*H) C cc x).card≤4001^4:=
    actualEarlierCentersPacking432 H hH C cc x (fun y hy z hz hne=>
      actualOriginalCentersSeparated432 (1000*H) H a ha (by omega) y z hy hz hne)
  have hM:=actualFirstRadiusTrialValid432 (1000*H) H C0 (4001^4) hC C cc old x hCount
  unfold actualOriginalRadius432
  rw [actualRadiusHistoryChosen432 _ _ _ _ _ _ _ x hx
      (actualOriginalTorusColorBound432 (1000*H) a x)]
  exact actualChosenRadiusBounds432 H C0 _ _ hC hRoom hM.1

/-- Literal all earlier endpoints separation in the FINAL original
cube radius history, including rejected candidate tests; earlier
radii have stabilized by the present color. -/
theorem actualOriginalRadiusEndpointSeparation432 (H C0:ℕ)(hH:0<H)(hC:0<C0)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a)(x y:Site n)
    (hx:x∈actualOriginalCenters432 (1000*H) H a)
    (hy:y∈actualOriginalCenters432 (1000*H) H a)
    (hc:actualOriginalTorusColor432 (1000*H) a y<
      actualOriginalTorusColor432 (1000*H) a x)
    (hnear:nativeSupDist x y≤1000*H)(j:Fin 4)(b b':Bool):
    (C0:ℤ)≤|actualEndpointSign432 b*(actualOriginalRadius432 H C0 a x:ℤ)-
      (actualNearOffset432 x y j+actualEndpointSign432 b'*
        (actualOriginalRadius432 H C0 a y:ℤ))|:=by
  classical
  let cc:=actualOriginalTorusColor432 (1000*H) a
  let C:=actualOriginalCenters432 (1000*H) H a
  let K:=Fintype.card (ActualOriginalCubeColors432 H)
  let old:=actualRadiusHistory432 (1000*H) H C0 (4001^4) C cc (cc x)
  have hCount:(actualRadiusEarlier432 (1000*H) C cc x).card≤4001^4:=
    actualEarlierCentersPacking432 H hH C cc x (fun u hu v hv hne=>
      actualOriginalCentersSeparated432 (1000*H) H a ha (by omega) u v hu hv hne)
  have hM:=actualFirstRadiusTrialValid432 (1000*H) H C0 (4001^4) hC C cc old x hCount
  have hq:(y,j,b,b')∈actualRadiusTestRoster432 (1000*H) C cc x:=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hy,hc,hnear⟩,Finset.mem_univ _⟩
  have hold:actualOriginalRadius432 H C0 a y=old y:=
    actualRadiusHistoryStable432 _ _ _ _ C cc (cc x) K y hc
      (Nat.le_of_lt (actualOriginalTorusColorBound432 (1000*H) a x))
  have hnew:actualOriginalRadius432 H C0 a x=actualCandidateRadius432 H C0
      (actualFirstRadiusTrial432 (1000*H) H C0 (4001^4) C cc old x):=
    actualRadiusHistoryChosen432 _ _ _ _ _ C cc x hx
      (actualOriginalTorusColorBound432 (1000*H) a x)
  rw [hold,hnew]
  exact le_of_not_gt (hM.2.1 (y,j,b,b') hq)

/-- Exact raw centered integer cube, in any lifted coordinate. -/
def actualCenteredCubeLift432 (X:Index)(R:ℕ):Rect where
  lo:=fun j=>X j-(R:ℤ)
  hi:=fun j=>X j+(R:ℤ)
  ordered := by
    intro j
    have h : 0 ≤ (R : ℤ) := by positivity
    omega

def actualOriginalCubes432 (H C0:ℕ)(hH:0<H)(hC:0<C0)
    (hRoom:2*C0*(16*4001^4+1)≤H)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a):Finset (PeriodicRect432 n H):=by
  classical
  exact (actualOriginalCenters432 (1000*H) H a).attach.image (fun x=>
    normalizeRect432 H (actualCenteredCubeLift432 (actualSiteLift432 x.val)
      (actualOriginalRadius432 H C0 a x.val)) (fun j=>by
      have hb: (actualOriginalRadius432 H C0 a x.val:ℤ)≤(2*H:ℤ):=by
        exact_mod_cast (actualOriginalRadiusValid432 H C0 hH hC hRoom a ha x.val x.property).2
      change actualSiteLift432 x.val j+(actualOriginalRadius432 H C0 a x.val:ℤ)-
        (actualSiteLift432 x.val j-(actualOriginalRadius432 H C0 a x.val:ℤ))≤(4*H:ℤ)
      omega))

/- Every actual unit lattice cube is contained in some original lifted
cube: H-cover picks center y, lift y relative to x with |v|≤H and
R_y≥H+1. The exact periodic ID is original center modulo n with same
absolute width. This lemma supplies the global local-window cover. -/
theorem actualOriginalUnitCubeCovered432 (H C0:ℕ)(hH:0<H)(hC:0<C0)
    (hRoom:2*C0*(16*4001^4+1)≤H)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a)(x:Site n)(z:QPoint432)
    (hz:∀j,(actualSiteLift432 x j:ℚ)≤z j∧z j≤(actualSiteLift432 x j:ℚ)+1):
    ∃P∈actualOriginalCubes432 H C0 hH hC hRoom a ha,periodicRectContains432 P z:=by
  classical
  obtain ⟨y,hy,hd⟩:=actualOriginalCentersCover432 (1000*H) H a x
  obtain ⟨v,hv,hb⟩:=nativeSupSpec x y
  let Y:=actualSiteLift432 x+v
  let R:=actualOriginalRadius432 H C0 a y
  have hR:=actualOriginalRadiusValid432 H C0 hH hC hRoom a ha y hy
  let Q:=actualCenteredCubeLift432 Y R
  have hQ:contains Q z:=by
    intro j
    have hdZ : (nativeSupDist x y : ℤ) ≤ (H : ℤ) := by exact_mod_cast hd
    have hV := abs_le.mp ((hb j).trans hdZ)
    have hR1:(H:ℤ)+1≤(R:ℤ):=by exact_mod_cast hR.1
    have hl:Q.lo j≤actualSiteLift432 x j:=by
      change actualSiteLift432 x j+v j-(R:ℤ)≤actualSiteLift432 x j
      omega
    have hu:actualSiteLift432 x j+1≤Q.hi j:=by
      change actualSiteLift432 x j+1≤actualSiteLift432 x j+v j+(R:ℤ)
      omega
    have hLq : (Q.lo j : ℚ) ≤ (actualSiteLift432 x j : ℚ) := by exact_mod_cast hl
    have hUq : (actualSiteLift432 x j : ℚ) + 1 ≤ (Q.hi j : ℚ) := by exact_mod_cast hu
    exact ⟨hLq.trans (hz j).1,(hz j).2.trans hUq⟩
  have hY:nativeDisplacement (n:=n) Y=y:=by
    funext j
    have hX:=congrFun (actualSiteLiftProjection432 x) j
    have hV:=congrFun hv j
    change (actualSiteLift432 x j:ZMod n)=x j at hX
    change x j+(v j:ZMod n)=y j at hV
    simpa [Y,nativeDisplacement,Pi.add_apply,Int.cast_add,hX] using hV
  have hw:∀j,Q.hi j-Q.lo j≤(4*H:ℤ):=by
    intro j
    have hR2:(R:ℤ)≤(2*H:ℤ):=by exact_mod_cast hR.2
    change Y j+(R:ℤ)-(Y j-(R:ℤ))≤(4*H:ℤ)
    omega
  let P : PeriodicRect432 n H := normalizeRect432 (n:=n) H Q hw
  have hP:P∈actualOriginalCubes432 H C0 hH hC hRoom a ha:=by
    unfold actualOriginalCubes432
    refine Finset.mem_image.mpr ⟨⟨y,hy⟩,Finset.mem_attach _ _,?_⟩
    apply Prod.ext
    · funext j
      have h1:=congrFun hY j
      have h2:=congrFun (actualSiteLiftProjection432 y) j
      change (Y j:ZMod n)=y j at h1
      change (actualSiteLift432 y j:ZMod n)=y j at h2
      change (((actualSiteLift432 y j-(R:ℤ):ℤ)):ZMod n)=
        (((Y j-(R:ℤ):ℤ)):ZMod n)
      simp [Int.cast_sub,h1,h2]
    · funext j
      apply Fin.ext
      change (actualSiteLift432 y j+(R:ℤ)-(actualSiteLift432 y j-(R:ℤ))).toNat=
        (Y j+(R:ℤ)-(Y j-(R:ℤ))).toNat
      congr 1;ring
  obtain ⟨k,hk⟩:=actualNormalizeRectLift432 (n:=n) H Q hw
  exact ⟨P,hP,⟨k,by rw [hk];exact hQ⟩⟩

#print axioms actualOriginalRadiusValid432
#print axioms actualOriginalRadiusEndpointSeparation432
#print axioms actualOriginalUnitCubeCovered432
end
end XuGap.ActualRepairInstructionOrbit851
