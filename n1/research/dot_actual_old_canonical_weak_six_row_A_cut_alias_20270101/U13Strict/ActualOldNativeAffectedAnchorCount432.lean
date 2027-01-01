import ActualOldNativeUnaffectedAnchor432
import ActualOldNativeWeakPhysicalGeometry432
import ActualOldNativeLiteralCenteredT0432

/-! Original p117 deterministic counting of affected coarse anchors:
each actual very-large input has at most four (fine positive face)
or two (noise bond) physical incident coarse sites. Every affected
anchor lies in one such actual native torus ball. No independence,
probability estimate or new small-field event is assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualReplicaPlaquette851
open scoped BigOperators
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {m:ℕ}[NeZero m]

/-- Actual radius-b ball as the original periodic image of integer
box lifts. No injection of that image is needed for its upper bound. -/
def actualOldNativeAffectedSiteBall432(b:ℕ)(y:NativeSite m):Finset (RawSite m):=
  Finset.univ.image (fun u:Fin 4→Fin (2*b+1)=>
    fromNativeSite (torusShift y (fun i=>((u i).val:ℤ)-(b:ℤ))))

theorem actualOldNativeAffectedSiteBallCard432(b:ℕ)(y:NativeSite m):
    (actualOldNativeAffectedSiteBall432 b y).card≤(2*b+1)^4:=by
  classical
  unfold actualOldNativeAffectedSiteBall432
  calc
    _≤(Finset.univ:Finset (Fin 4→Fin (2*b+1))).card:=Finset.card_image_le
    _=_:=by simp [Fintype.card_pi]

theorem actualOldNativeAffectedSiteInBall432(b:ℕ)(y:NativeSite m)(q:RawSite m)
    (h:nativeSupDist (toNativeSite q) y≤b):q∈actualOldNativeAffectedSiteBall432 b y:=by
  classical
  rw [actualOldNativeWeakSupSymm432] at h
  obtain ⟨z,hz,hb⟩:=nativeSupSpec y (toNativeSite q)
  have hBound(i:Fin 4):|z i|≤(b:ℤ):=(hb i).trans (by exact_mod_cast h)
  have h0(i:Fin 4):0≤z i+(b:ℤ):=by have hi:=abs_le.mp (hBound i);omega
  have hlt(i:Fin 4):(z i+(b:ℤ)).toNat<2*b+1:=by
    have hi:=abs_le.mp (hBound i)
    have he:Int.ofNat (z i+(b:ℤ)).toNat=z i+(b:ℤ):=Int.toNat_of_nonneg (h0 i)
    omega
  let u:Fin 4→Fin (2*b+1):=fun i=>⟨(z i+(b:ℤ)).toNat,hlt i⟩
  have hu:(fun i=>((u i).val:ℤ)-(b:ℤ))=z:=by
    funext i
    change ((z i+(b:ℤ)).toNat:ℤ)-(b:ℤ)=z i
    rw [Int.toNat_of_nonneg (h0 i)]
    omega
  unfold actualOldNativeAffectedSiteBall432
  refine Finset.mem_image.mpr ⟨u,Finset.mem_univ _,?_⟩
  rw [hu,hz]
  apply siteCoordInjective
  intro i
  exact fromNativeSiteCoord _ i

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q cut
def actualOldNativeVeryLargeFine432(T:ℝ):Finset (RegisteredFace N.val):=by
  classical exact Finset.univ.filter (fun p=>T<chord ((X).fineGroup p))
def actualOldNativeVeryLargeNoise432(T:ℝ):Finset (RegisteredBond M.val):=by
  classical exact Finset.univ.filter (fun p=>T<chord ((X).noiseGroup p))
def actualOldNativeAffectedAnchors432(R T:ℝ):Finset (RawSite M.val):=by
  classical exact Finset.univ.filter (fun q=>¬actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q R T)

theorem actualOldNativeAffectedAnchorsCount432(R T:ℝ)(b:ℕ)(hR:∀q:RawSite M.val,∀y:NativeSite M.val,
    (nativeSupDist (toNativeSite q) y:ℝ)≤R→nativeSupDist (toNativeSite q) y≤b):
    (actualOldNativeAffectedAnchors432 S step row v U Ubar W Q cut R T).card≤
    4*(2*b+1)^4*(actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T).card+
    2*(2*b+1)^4*(actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T).card:=by
  classical
  let AF:=actualOldNativeVeryLargeFine432 S step row v U Ubar W Q cut T
  let AN:=actualOldNativeVeryLargeNoise432 S step row v U Ubar W Q cut T
  let Fball:=fun p:RegisteredFace N.val=>(physicalFineIncident X step.L p).biUnion (actualOldNativeAffectedSiteBall432 b)
  let Nball:=fun p:RegisteredBond M.val=>(physicalNoiseIncident X p).biUnion (actualOldNativeAffectedSiteBall432 b)
  let Bf:=AF.biUnion Fball
  let Bn:=AN.biUnion Nball
  have hSub:actualOldNativeAffectedAnchors432 S step row v U Ubar W Q cut R T⊆Bf∪Bn:=by
    intro q hq
    have hq':¬actualOldNativeUnaffectedAnchor432 S step row v U Ubar W Q cut q R T:=(Finset.mem_filter.mp hq).2
    unfold actualOldNativeUnaffectedAnchor432 at hq'
    rw [not_and_or,not_not,not_not] at hq'
    rcases hq' with ⟨p,hp,y,hy,hdy⟩|⟨p,hp,y,hy,hdy⟩
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,
        Finset.mem_biUnion.mpr ⟨y,hy,actualOldNativeAffectedSiteInBall432 b y q (hR q y hdy)⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,
        Finset.mem_biUnion.mpr ⟨y,hy,actualOldNativeAffectedSiteInBall432 b y q (hR q y hdy)⟩⟩
  have hFcard(p:RegisteredFace N.val): (Fball p).card≤4*(2*b+1)^4:=by
    have hi:(physicalFineIncident X step.L p).card≤4:=by
      unfold physicalFineIncident
      exact Finset.card_le_four
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun y _=>actualOldNativeAffectedSiteBallCard432 b y)).trans
      (Nat.mul_le_mul_right _ hi)
  have hNcard(p:RegisteredBond M.val): (Nball p).card≤2*(2*b+1)^4:=by
    have hi:(physicalNoiseIncident X p).card≤2:=by
      unfold physicalNoiseIncident
      exact Finset.card_le_two
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun y _=>actualOldNativeAffectedSiteBallCard432 b y)).trans
      (Nat.mul_le_mul_right _ hi)
  have hF:=Finset.card_biUnion_le_card_mul AF Fball _ (fun p _=>hFcard p)
  have hN:=Finset.card_biUnion_le_card_mul AN Nball _ (fun p _=>hNcard p)
  exact (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by
    simpa only [Bf,Bn,mul_comm AF.card,mul_comm AN.card] using Nat.add_le_add hF hN))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedSiteBallCard432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedSiteInBall432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffectedAnchorsCount432
