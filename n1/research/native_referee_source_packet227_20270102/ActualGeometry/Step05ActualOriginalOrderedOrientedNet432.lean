import Step05ActualOriginalPeriodicStratification432
import ActualOldNativeOriginalRepairLocalNet432
import OriginalActualRepairCompactAngle851

/-! Ordered original finite reference frame net. Order is determined
on oriented integer reference keys, then transported; never fresh
Finset.toList after transforming physical frame values. Compact
group net and two-endpoint boundary fit already available. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
  ActualRepairLocalNet851 ActualRepairPathCompatibility851
  ActualRepairCompactAngle851 ActualU1GaugeAdmissionU01 ActualGeneratedSeedGeometry851
  ActualReplicaPlaquette851 ActualNativeCurvatureChord851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
abbrev Gauge:=ActualFiniteSU2OverlapU01.SU2

/-- Physical integer sites of a periodic cell, not only edge
vertices: the actual minimum-color anchor exists also for dimension0. -/
def actualPeriodicCellSites432 {H:ℕ}(P:PeriodicRect432 n H):Finset (Site n):=by
  classical
  exact Finset.univ.image (fun q:RectSites (standardRectLift432 P)=>
    nativeDisplacement (rectSiteIndex (standardRectLift432 P) q))

theorem actualPeriodicCellSitesNonempty432 {H:ℕ}(P:PeriodicRect432 n H):
    (actualPeriodicCellSites432 P).Nonempty:=by
  classical
  let q:RectSites (standardRectLift432 P):=fun j=>
    ⟨(standardRectLift432 P).lo j,Finset.mem_Icc.mpr
      ⟨le_rfl,(standardRectLift432 P).ordered j⟩⟩
  exact ⟨nativeDisplacement (rectSiteIndex (standardRectLift432 P) q),
    Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩⟩

/-- Unique lowest actual original proper color cell site. The
definition uses canonical finite minimum value; equality on local
record roster fixes the chosen anchor. -/
def actualCellMinColorSite432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H):Site n:=by
  classical
  let S:=actualPeriodicCellSites432 P
  let T:=S.image (actualOriginalTorusColor432 r a)
  have hT:T.Nonempty:=(actualPeriodicCellSitesNonempty432 P).image _
  exact Classical.choose (Finset.mem_image.mp (Finset.min'_mem T hT))

theorem actualCellMinColorSiteMem432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H):
    actualCellMinColorSite432 r a P∈actualPeriodicCellSites432 P:=by
  classical
  let S:=actualPeriodicCellSites432 P
  let T:=S.image (actualOriginalTorusColor432 r a)
  have hT:T.Nonempty:=(actualPeriodicCellSitesNonempty432 P).image _
  have hW:∃x∈S,actualOriginalTorusColor432 r a x=T.min' hT:=Finset.mem_image.mp (Finset.min'_mem T hT)
  change Classical.choose hW∈S
  exact (Classical.choose_spec hW).1

theorem actualCellMinColorSiteLeast432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H)(y:Site n)(hy:y∈actualPeriodicCellSites432 P):
    actualOriginalTorusColor432 r a (actualCellMinColorSite432 r a P)≤
      actualOriginalTorusColor432 r a y:=by
  classical
  let S:=actualPeriodicCellSites432 P
  let T:=S.image (actualOriginalTorusColor432 r a)
  have hT:T.Nonempty:=(actualPeriodicCellSitesNonempty432 P).image _
  have hW:∃x∈S,actualOriginalTorusColor432 r a x=T.min' hT:=Finset.mem_image.mp (Finset.min'_mem T hT)
  change actualOriginalTorusColor432 r a (Classical.choose hW)≤actualOriginalTorusColor432 r a y
  rw [(Classical.choose_spec hW).2]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)

/-- Displacement bound inside actual cell. No artificial anchor
distance: use same lifted rectangle and actual projected sites. -/
theorem actualCellSiteDistance432 {H:ℕ}(P:PeriodicRect432 n H)(x y:Site n)
    (hx:x∈actualPeriodicCellSites432 P)(hy:y∈actualPeriodicCellSites432 P):
    nativeSupDist x y≤4*H:=by
  classical
  obtain ⟨u,_,hu⟩:=Finset.mem_image.mp hx
  obtain ⟨v,_,hv⟩:=Finset.mem_image.mp hy
  let X:=rectSiteIndex (standardRectLift432 P) u
  let Y:=rectSiteIndex (standardRectLift432 P) v
  apply Nat.find_min' (existsRadius x y)
  refine ⟨Y-X,?_,?_⟩
  · funext j
    have hX:=congrFun hu j
    have hY:=congrFun hv j
    change (X j:ZMod n)=x j at hX
    change (Y j:ZMod n)=y j at hY
    simp [torusShift,Pi.sub_apply,Int.cast_sub,←hX,←hY]
  · intro j
    have hU:=Finset.mem_Icc.mp (u j).property
    have hV:=Finset.mem_Icc.mp (v j).property
    have hW:=standardWidthBound432 P j
    change |(v j).val-(u j).val|≤(4*H:ℤ)
    exact abs_le.mpr ⟨by omega,by omega⟩

theorem actualCellMinColorUnique432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*r) a)(hH:4*H≤r)
    (P:PeriodicRect432 n H)(y:Site n)(hy:y∈actualPeriodicCellSites432 P)
    (he:actualOriginalTorusColor432 r a y=
      actualOriginalTorusColor432 r a (actualCellMinColorSite432 r a P)):
    y=actualCellMinColorSite432 r a P:=by
  by_contra h
  exact actualOriginalTorusProper432 r a ha y _ ((actualCellSiteDistance432 P _ _
    hy (actualCellMinColorSiteMem432 r a P)).trans hH) h he

def actualCellOrientation432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H):PhysicalSignedTagGroup:=
  actualInstructionCentralMark432 r a (actualSiteLift432 (actualCellMinColorSite432 r a P))

/-- Actual canonical oriented relative coordinate. A_f is the
pullback inverse of forward signed axes, as original canonical
record. Physical frame group charge action is separate below. -/
def actualCellOrientedKey432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H)(x:Site n):Index:=
  let f:=actualCellOrientation432 r a P
  signedAxis (actualTagAxisPerm432 f) (actualTagAxisSign432 f)
    (actualNearOffset432 (actualCellMinColorSite432 r a P) x)

theorem actualCellKeyInjective432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H):Function.Injective (actualCellOrientedKey432 r a P):=by
  intro x y h
  unfold actualCellOrientedKey432 at h
  let f:=actualCellOrientation432 r a P
  have hNear:actualNearOffset432 (actualCellMinColorSite432 r a P) x=
      actualNearOffset432 (actualCellMinColorSite432 r a P) y:=by
    funext j
    have he:=congrFun h ((actualTagAxisPerm432 f).symm j)
    change (if actualTagAxisSign432 f ((actualTagAxisPerm432 f).symm j) then
      -actualNearOffset432 (actualCellMinColorSite432 r a P) x
        (actualTagAxisPerm432 f ((actualTagAxisPerm432 f).symm j)) else
      actualNearOffset432 (actualCellMinColorSite432 r a P) x
        (actualTagAxisPerm432 f ((actualTagAxisPerm432 f).symm j)))=
      (if actualTagAxisSign432 f ((actualTagAxisPerm432 f).symm j) then
      -actualNearOffset432 (actualCellMinColorSite432 r a P) y
        (actualTagAxisPerm432 f ((actualTagAxisPerm432 f).symm j)) else
      actualNearOffset432 (actualCellMinColorSite432 r a P) y
        (actualTagAxisPerm432 f ((actualTagAxisPerm432 f).symm j))) at he
    by_cases ht:actualTagAxisSign432 f ((actualTagAxisPerm432 f).symm j)
    · simpa [ht] using he
    · simpa [ht] using he
  have hX:torusShift (actualCellMinColorSite432 r a P)
    (actualNearOffset432 (actualCellMinColorSite432 r a P) x)=x:=(actualNearOffsetSpec432 _ _).1
  have hY:torusShift (actualCellMinColorSite432 r a P)
    (actualNearOffset432 (actualCellMinColorSite432 r a P) y)=y:=(actualNearOffsetSpec432 _ _).1
  rw [hNear,hY] at hX
  exact hX.symm

/-- Literal complex conjugation in the fundamental SU2 is
conjugation by the real quaternion J=(0,0,1,0). Source group
identity gives exact chord isometry independently of coordinate
orientation. -/
def actualChargeJ432:Gauge:=unitQuat 0 0 1 0 (by norm_num)

theorem actualChargeJFundamental432 (u:Gauge)(i j:Fin 2):
    ActualFiniteSU2OverlapU01.fundamental (actualChargeJ432*u*actualChargeJ432⁻¹) i j=
      star (ActualFiniteSU2OverlapU01.fundamental u i j):=by
  have hForm:=fundamental_form u
  have h10:=congrArg (fun A:ActualFiniteSU2OverlapU01.Mat2=>A 1 0) hForm
  have h11:=congrArg (fun A:ActualFiniteSU2OverlapU01.Mat2=>A 1 1) hForm
  simp at h10 h11
  rw [fund_mul,fund_mul,fund_inv]
  unfold actualChargeJ432
  rw [unitQuat_fund]
  fin_cases i <;> fin_cases j <;>
    simp [quat,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.star_apply,Fin.sum_univ_two,h10,h11]

def actualChargeNetTransport432 (f:PhysicalSignedTagGroup)(u:Gauge):Gauge:=
  if f.2=1 then u else actualChargeJ432*u*actualChargeJ432⁻¹

def actualChargeNetPullback432 (f:PhysicalSignedTagGroup)(u:Gauge):Gauge:=
  if f.2=1 then u else actualChargeJ432⁻¹*u*actualChargeJ432

theorem actualChargeTransportInverse432 (f:PhysicalSignedTagGroup)(u:Gauge):
    actualChargeNetTransport432 f (actualChargeNetPullback432 f u)=u:=by
  unfold actualChargeNetTransport432 actualChargeNetPullback432
  by_cases h:f.2=1
  · simp [h]
  · simp only [if_neg h];group

theorem actualChargeTransportChord432 (f:PhysicalSignedTagGroup)(u v:Gauge):
    chord (actualChargeNetTransport432 f u*(actualChargeNetTransport432 f v)⁻¹)=chord (u*v⁻¹):=by
  unfold actualChargeNetTransport432
  by_cases h:f.2=1
  · simp [h]
  · simp only [if_neg h]
    have he:(actualChargeJ432*u*actualChargeJ432⁻¹)*
      (actualChargeJ432*v*actualChargeJ432⁻¹)⁻¹=
      actualChargeJ432*(u*v⁻¹)*actualChargeJ432⁻¹:=by group
    rw [he,chordConj]

/-- Fixed ordered reference net on finite oriented integer key set.
Order is enumerated BEFORE the physical transport, so the original
first-fit order survives coordinate and charge maps. -/
def actualOrderedReferenceAssignments432 (keys:Finset Index)(s:Finset Gauge):
    List (↥keys → ↥s):=
  List.ofFn (fun k:Fin (Fintype.card (↥keys → ↥s))=>
    (Fintype.equivFin (↥keys → ↥s)).symm k)

theorem actualOrderedReferenceAssignmentsAll432 (keys:Finset Index)(s:Finset Gauge)
    (f:↥keys → ↥s):f∈actualOrderedReferenceAssignments432 keys s:=by
  unfold actualOrderedReferenceAssignments432
  exact List.mem_ofFn.mpr ⟨Fintype.equivFin _ f,(Fintype.equivFin _).symm_apply_apply f⟩

def actualOrientedFrameKeys432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H)(S:Finset (Site n)):Finset Index:=
  S.image (actualCellOrientedKey432 r a P)

def actualOrientedFrameTransport432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H)(S:Finset (Site n))(s:Finset Gauge)
    (f:↥(actualOrientedFrameKeys432 r a P S) → ↥s):Site n → Gauge:=by
  classical
  exact fun x=>if hx:x∈S then
    actualChargeNetTransport432 (actualCellOrientation432 r a P)
      (f ⟨actualCellOrientedKey432 r a P x,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩).val
    else 1

def actualOriginalOrientedNet432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H)(S:Finset (Site n))(s:Finset Gauge):List (Site n → Gauge):=
  (actualOrderedReferenceAssignments432 (actualOrientedFrameKeys432 r a P S) s).map
    (actualOrientedFrameTransport432 r a P S s)

/-- Actual boundary net approximation of any candidate frame:
choose reference values at the true canonical inverse key, then
apply the group isometric charge transport. Membership is in the
same fixed ORDERED frame list used by firstFit. -/
theorem actualOriginalOrientedNetApprox432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H)(S:Finset (Site n))(s:Finset Gauge)(ε:ℝ)
    (hnet:∀u:Gauge,∃v∈s,chord (u*v⁻¹)≤ε)(g:Site n → Gauge):
    ∃f∈actualOriginalOrientedNet432 r a P S s,∀x∈S,chord (g x*(f x)⁻¹)≤ε:=by
  classical
  let keys:=actualOrientedFrameKeys432 r a P S
  let orientation:=actualCellOrientation432 r a P
  have hPre:∀k:↥keys,∃x∈S,actualCellOrientedKey432 r a P x=k.val:=
    fun k=>Finset.mem_image.mp k.property
  choose x hx hkey using hPre
  have hApproach:∀k:↥keys,∃v:↥s,
      chord (actualChargeNetPullback432 orientation (g (x k))*v.val⁻¹)≤ε:=by
    intro k
    obtain ⟨v,hv,h⟩:=hnet (actualChargeNetPullback432 orientation (g (x k)))
    exact ⟨⟨v,hv⟩,h⟩
  choose f hf using hApproach
  let F:=actualOrientedFrameTransport432 r a P S s f
  refine ⟨F,List.mem_map.mpr ⟨f,actualOrderedReferenceAssignmentsAll432 keys s f,rfl⟩,?_⟩
  intro y hy
  let k:↥keys:=⟨actualCellOrientedKey432 r a P y,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
  have he:x k=y:=actualCellKeyInjective432 r a P (hkey k)
  have hF:F y=actualChargeNetTransport432 orientation (f k).val:=by
    unfold F actualOrientedFrameTransport432
    rw [dif_pos hy]
  have hh:=actualChargeTransportChord432 orientation
    (actualChargeNetPullback432 orientation (g y)) (f k).val
  rw [actualChargeTransportInverse432] at hh
  rw [hF,hh]
  simpa [he] using hf k

/-- Integer site of a periodic rectangle's closure belongs to
its exact finite original site set. -/
theorem actualIntegerPointInCellSites432 {H:ℕ}(P:PeriodicRect432 n H)
    (Y:Index)(h:periodicRectContains432 P (fun j=>(Y j:ℚ))):
    nativeDisplacement (n:=n) Y∈actualPeriodicCellSites432 P:=by
  classical
  obtain ⟨k,hk⟩:=h
  let t:=periodShiftVector432 n k
  let R:=standardRectLift432 P
  let q:RectSites R:=fun j=>⟨Y j-t j,by
    have hh:=hk j
    change ((R.lo j+t j:ℤ):ℚ)≤(Y j:ℚ)∧
      (Y j:ℚ)≤((R.hi j+t j:ℤ):ℚ) at hh
    have hl:R.lo j+t j≤Y j:=by exact_mod_cast hh.1
    have hu:Y j≤R.hi j+t j:=by exact_mod_cast hh.2
    exact Finset.mem_Icc.mpr (by omega)⟩
  have hproj:nativeDisplacement (n:=n) (rectSiteIndex R q)=nativeDisplacement Y:=by
    funext j
    change ((Y j-t j:ℤ):ZMod n)=(Y j:ZMod n)
    simp [t,periodShiftVector432,Int.cast_sub,Int.cast_mul]
  exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hproj⟩

theorem actualOriginalClosureEndpointsInCell432 {H:ℕ}(P:PeriodicRect432 n H)
    (e:ActualFiniteSU2OverlapU01.Link n)
    (h:periodicRectContains432 P (actualStoredLinkMid432 e)):
    toNativeSite e.1∈actualPeriodicCellSites432 P ∧
      toNativeSite (ActualFiniteSU2OverlapU01.advance e.1 e.2)∈actualPeriodicCellSites432 P:=by
  obtain ⟨k,hk⟩:=h
  let X:=actualSiteLift432 (toNativeSite e.1)
  obtain ⟨hX,hY⟩:=actualLiftedLinkWhole432 _ X e.2 hk
  have hxIn:=actualIntegerPointInCellSites432 P X ⟨k,hX⟩
  have hyIn:=actualIntegerPointInCellSites432 P (X+actualAxisUnit432 e.2) ⟨k,hY⟩
  have hXproj:=actualSiteLiftProjection432 (toNativeSite e.1)
  change nativeDisplacement (n:=n) X=toNativeSite e.1 at hXproj
  rw [hXproj] at hxIn
  obtain ⟨t,ht⟩:=actualAdvanceLiftPeriod432 e.1 e.2
  have hYproj:nativeDisplacement (n:=n) (X+actualAxisUnit432 e.2)=
      toNativeSite (ActualFiniteSU2OverlapU01.advance e.1 e.2):=by
    rw [←actualSiteLiftProjection432 (toNativeSite (ActualFiniteSU2OverlapU01.advance e.1 e.2)),ht]
    funext j
    simp [X,nativeDisplacement,Pi.add_apply,Int.cast_add,periodShiftVector432,Int.cast_mul]
  rw [hYproj] at hyIn
  exact ⟨hxIn,hyIn⟩

theorem actualFromToSite432 (x:ActualFiniteSU2OverlapU01.Site n):
    fromNativeSite (toNativeSite x)=x:=by
  apply siteCoordInjective
  intro j
  exact fromNativeSiteCoord (toNativeSite x) j

section
variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r a originalCubes

/-- Actual physical tuple-site frame list transported from native
oriented keys. Full finite original cell site set, dimension0
included; all physical link endpoints in it. -/
def actualOriginalPhysicalOrderedCellNet432 (s:Finset Gauge)(c:Cell):
    List (ActualFiniteSU2OverlapU01.Site n → Gauge):=
  (actualOriginalOrientedNet432 r a c.val (actualPeriodicCellSites432 c.val) s).map
    (fun f x=>f (toNativeSite x))

theorem actualOriginalOrderedCellNetCandidate432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (U:ActualFiniteSU2OverlapU01.Config n)(c:Cell)(R ε:ℝ)(s:Finset Gauge)
    (hnet:∀u:Gauge,∃v∈s,chord (u*v⁻¹)≤ε)
    (hGeom:∃g:ActualFiniteSU2OverlapU01.Site n → Gauge,
      boundaryFit (actualPeriodicCellComplex432 r a originalCubes G) U c g (R-2*ε)):
    ∃f∈actualOriginalPhysicalOrderedCellNet432 r a originalCubes s c,
      boundaryFit (actualPeriodicCellComplex432 r a originalCubes G) U c f R:=by
  classical
  obtain ⟨g,hg⟩:=hGeom
  obtain ⟨f,hf,hApprox⟩:=actualOriginalOrientedNetApprox432 r a c.val
    (actualPeriodicCellSites432 c.val) s ε hnet (fun x=>g (fromNativeSite x))
  let F:ActualFiniteSU2OverlapU01.Site n → Gauge:=fun x=>f (toNativeSite x)
  refine ⟨F,List.mem_map.mpr ⟨f,hf,rfl⟩,?_⟩
  intro e he hb
  have hMid:periodicRectContains432 c.val (actualStoredLinkMid432 e):=(Finset.mem_filter.mp he).2
  obtain ⟨h1,h2⟩:=actualOriginalClosureEndpointsInCell432 c.val e hMid
  have hE1:=hApprox (toNativeSite e.1) h1
  have hE2:=hApprox (toNativeSite (ActualFiniteSU2OverlapU01.advance e.1 e.2)) h2
  try simp only [actualFromToSite432] at hE1 hE2
  have hh:=approxGaugeFrameEdge U g F e ε (R-2*ε) hE1 hE2 (hg e he hb)
  exact hh.trans (by linarith)

end

#print axioms actualChargeJFundamental432
#print axioms actualOriginalOrderedCellNetCandidate432

#print axioms actualCellMinColorUnique432
#print axioms actualChargeTransportChord432
#print axioms actualOriginalOrientedNetApprox432
end
end XuGap.ActualRepairRectCuts432
