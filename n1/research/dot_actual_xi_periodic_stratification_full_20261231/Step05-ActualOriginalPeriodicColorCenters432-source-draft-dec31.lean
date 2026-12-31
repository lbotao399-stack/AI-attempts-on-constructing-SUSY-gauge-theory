import Step05ActualOriginalCanonicalColorRecord432
import OriginalActualNativeH2OwnerJoin851
import Mathlib.Data.ZMod.Basic

/-! Exact periodicity of actual original ξ colors, not independent
chosen priorities. Greedy proper-color center pass is the original
finite procedure. This source is not native replayed. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem nativeDisplacementAddCongr432 (x y z:Index)
    (h:nativeDisplacement (n:=n) x=nativeDisplacement y):
    nativeDisplacement (n:=n) (x+z)=nativeDisplacement (y+z):=by
  funext j
  have hh:=congrFun h j
  simp only [nativeDisplacement] at hh
  simp only [nativeDisplacement,Pi.add_apply,Int.cast_add]
  rw [hh]

theorem nativeDisplacementScaledCongr432 (x y z:Index)
    (h:nativeDisplacement (n:=n) x=nativeDisplacement y):
    nativeDisplacement (n:=384*n) (384•x+z)=
      nativeDisplacement (384•y+z):=by
  funext j
  have hh:=congrFun h j
  change (x j:ZMod n)=(y j:ZMod n) at hh
  obtain ⟨k,hk⟩: (n:ℤ)∣y j-x j:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hh
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k,?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul]
  push_cast
  linarith [congrArg (fun t:ℤ=>384*t) hk]

theorem actualColorLiftPointCongr432 (R:ℕ)
    (a:DisplacementFields (n:=n) R)(v x y:Index)
    (h:nativeDisplacement (n:=n) x=nativeDisplacement y):
    actualColorLift R a v x=actualColorLift R a v y:=by
  unfold actualColorLift
  split
  · rw [h]
  · rfl

theorem actualFiniteColorRecordPointCongr432 (R:ℕ)
    (a:DisplacementFields (n:=n) R)(x y:Index)
    (v:RecordDisplacement R)(z:RecordBall R)
    (h:nativeDisplacement (n:=n) x=nativeDisplacement y):
    finiteColorRead R (actualColorLift R a) x v z=
      finiteColorRead R (actualColorLift R a) y v z:=by
  exact actualColorLiftPointCongr432 R a _ _ _
    (nativeDisplacementAddCongr432 x y z.val h)

theorem actualFiniteAuxRecordPointCongr432 (R:ℕ)
    (a:ScaledMarks n PhysicalSignedTagGroup)(x y:Index)(z:RecordBall R)
    (h:nativeDisplacement (n:=n) x=nativeDisplacement y):
    finiteAuxRead 384 R (actualAuxLift a) x z=
      finiteAuxRead 384 R (actualAuxLift a) y z:=by
  unfold finiteAuxRead actualAuxLift
  rw [nativeDisplacementScaledCongr432 x y z.val h]

/-- Equality of projected sites, including wrapped centers/periodic
rectangle lifts, implies equality of the literal normalized color. -/
theorem actualOriginalPeriodicColor432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x y:Index)(h:nativeDisplacement (n:=n) x=nativeDisplacement y):
    actualOriginalInstructionColor432 r a x=actualOriginalInstructionColor432 r a y:=by
  have hcentral:actualInstructionCentralMark432 r a x=actualInstructionCentralMark432 r a y:=
    actualFiniteAuxRecordPointCongr432 (384^2*r) a.2 x y _ h
  unfold actualOriginalInstructionColor432
  congr 1
  unfold actualNormalizedInstructionRecord432
  dsimp only
  rw [hcentral]
  congr 1
  · funext v z
    exact actualFiniteColorRecordPointCongr432 (384*r) a.1 x y _ _ h
  · funext w
    rw [actualFiniteAuxRecordPointCongr432 (384^2*r) a.2 x y _ h]

def actualSiteLift432 (x:Site n):Index:=fun j=>(x j).val

theorem actualSiteLiftProjection432 (x:Site n):
    nativeDisplacement (n:=n) (actualSiteLift432 x)=x:=by
  funext j
  simp [actualSiteLift432,nativeDisplacement]

def actualOriginalTorusColor432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x:Site n):ℕ:=
  (actualOriginalInstructionColor432 r a (actualSiteLift432 x)).val

theorem actualOriginalTorusColorBound432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x:Site n):actualOriginalTorusColor432 r a x<Fintype.card (ActualNormalizedInstructionRecord432 r):=
  (actualOriginalInstructionColor432 r a (actualSiteLift432 x)).isLt

theorem actualOriginalTorusProper432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0<instructionLaw (384*r) a)(x y:Site n)(hd:nativeSupDist x y≤r)
    (hne:x≠y):actualOriginalTorusColor432 r a x≠actualOriginalTorusColor432 r a y:=by
  intro h
  obtain ⟨v,hv,hb⟩:=nativeSupSpec x y
  let X:=actualSiteLift432 x
  let Y:=X+v
  have hY:nativeDisplacement (n:=n) Y=y:=by
    funext j
    have hh:=congrFun hv j
    change x j+(v j:ZMod n)=y j at hh
    have hx:=congrFun (actualSiteLiftProjection432 x) j
    change (X j:ZMod n)=x j at hx
    simpa [Y,nativeDisplacement,Pi.add_apply,Int.cast_add,hx] using hh
  have hXY:Y≠X:=by
    intro he
    apply hne
    rw [he,actualSiteLiftProjection432] at hY
    exact hY
  have hnear:∀j,|Y j-X j|≤(r:ℤ):=by
    intro j
    have he:Y j-X j=v j:=by dsimp [Y];omega
    rw [he]
    exact (hb j).trans (by exact_mod_cast hd)
  apply actualOriginalProperColor432 r a ha X Y hnear hXY
  apply Fin.ext
  have hEq:=actualOriginalPeriodicColor432 r a Y (actualSiteLift432 y)
    (hY.trans (actualSiteLiftProjection432 y).symm)
  change (actualOriginalInstructionColor432 r a X).val=
    (actualOriginalInstructionColor432 r a Y).val
  rw [hEq]
  exact h

theorem actualSupDistSymm432 (x y:Site n):nativeSupDist x y=nativeSupDist y x:=by
  have reverse:∀u v:Site n,nativeSupDist v u≤nativeSupDist u v:=by
    intro u v
    obtain ⟨r,hr,hb⟩:=nativeSupSpec u v
    apply Nat.find_min' (existsRadius v u)
    refine ⟨-r,?_,?_⟩
    · funext j
      have hh:=congrFun hr j
      change u j+(r j:ZMod n)=v j at hh
      simp [torusShift,Pi.neg_apply,Int.cast_neg,←hh]
    · intro j;simpa using hb j
  exact le_antisymm (reverse y x) (reverse x y)

def actualColorGreedyCenters432 (cc:Site n→ℕ)(H:ℕ):ℕ→Finset (Site n)
  | 0=>∅
  | k+1=>
    let old:=actualColorGreedyCenters432 cc H k
    old∪Finset.univ.filter (fun x=>cc x=k∧∀y∈old,H<nativeSupDist x y)

theorem actualCenterSuccContains432 (cc:Site n→ℕ)(H k:ℕ):
    actualColorGreedyCenters432 cc H k⊆actualColorGreedyCenters432 cc H (k+1):=by
  intro x hx
  exact Finset.mem_union_left _ hx

theorem actualCenterMonotone432 (cc:Site n→ℕ)(H:ℕ):
    Monotone (actualColorGreedyCenters432 cc H):=
  monotone_nat_of_le_succ (actualCenterSuccContains432 cc H)

theorem actualCenterColorEarlier432 (cc:Site n→ℕ)(H k:ℕ)
    (x:Site n)(hx:x∈actualColorGreedyCenters432 cc H k):cc x<k:=by
  induction k with
  | zero =>simp [actualColorGreedyCenters432] at hx
  | succ k ih =>
    rcases Finset.mem_union.mp hx with h|h
    · exact (ih h).trans (Nat.lt_succ_self _)
    · rw [(Finset.mem_filter.mp h).2.1]
      exact Nat.lt_succ_self _

theorem actualGreedySeparation432 (cc:Site n→ℕ)(H:ℕ)
    (hproper:∀x y:Site n,x≠y→nativeSupDist x y≤H→cc x≠cc y):
    ∀k x y,x∈actualColorGreedyCenters432 cc H k→
      y∈actualColorGreedyCenters432 cc H k→x≠y→H<nativeSupDist x y:=by
  intro k
  induction k with
  | zero =>simp [actualColorGreedyCenters432]
  | succ k ih =>
    intro x y hx hy hne
    rcases Finset.mem_union.mp hx with hxo|hxn <;>
      rcases Finset.mem_union.mp hy with hyo|hyn
    · exact ih x y hxo hyo hne
    · rw [actualSupDistSymm432]
      exact (Finset.mem_filter.mp hyn).2.2 x hxo
    · exact (Finset.mem_filter.mp hxn).2.2 y hyo
    · by_contra! h
      exact hproper x y hne h
        (((Finset.mem_filter.mp hxn).2.1).trans ((Finset.mem_filter.mp hyn).2.1).symm)

theorem actualGreedyCoverage432 (cc:Site n→ℕ)(H K:ℕ)
    (hcc:∀x,cc x<K)(x:Site n):
    ∃y∈actualColorGreedyCenters432 cc H K,nativeSupDist x y≤H:=by
  classical
  let k:=cc x
  let S:=actualColorGreedyCenters432 cc H k
  by_cases h:∃y∈S,nativeSupDist x y≤H
  · obtain ⟨y,hy,hdy⟩:=h
    exact ⟨y,actualCenterMonotone432 cc H (Nat.le_of_lt (hcc x)) hy,hdy⟩
  · have hn:∀y∈S,H<nativeSupDist x y:=by
      intro y hy
      by_contra! h'
      exact h ⟨y,hy,h'⟩
    have hx:x∈actualColorGreedyCenters432 cc H (k+1):=
      Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hn⟩)
    refine ⟨x,actualCenterMonotone432 cc H (hcc x) hx,?_⟩
    have hz:nativeSupDist x x≤0:=by
      apply Nat.find_min' (existsRadius x x)
      exact ⟨0,by funext j;simp [torusShift],by intro j;simp⟩
    omega

def actualOriginalCenters432 (r H:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup):Finset (Site n):=
  actualColorGreedyCenters432 (actualOriginalTorusColor432 r a) H
    (Fintype.card (ActualNormalizedInstructionRecord432 r))

theorem actualOriginalCentersCover432 (r H:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)(x:Site n):
    ∃y∈actualOriginalCenters432 r H a,nativeSupDist x y≤H:=
  actualGreedyCoverage432 _ H _ (actualOriginalTorusColorBound432 r a) x

theorem actualOriginalCentersSeparated432 (r H:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0<instructionLaw (384*r) a)(hH:H≤r)(x y:Site n)
    (hx:x∈actualOriginalCenters432 r H a)(hy:y∈actualOriginalCenters432 r H a)(hne:x≠y):
    H<nativeSupDist x y:=
  actualGreedySeparation432 _ H (fun u v huv hd=>
    actualOriginalTorusProper432 r a ha u v (hd.trans hH) huv) _ x y hx hy hne

#print axioms actualOriginalPeriodicColor432
#print axioms actualOriginalCentersCover432
#print axioms actualOriginalCentersSeparated432
end
end XuGap.ActualRepairInstructionOrbit851
