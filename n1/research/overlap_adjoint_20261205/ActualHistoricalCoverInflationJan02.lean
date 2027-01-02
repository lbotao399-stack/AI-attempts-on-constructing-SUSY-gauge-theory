import ActualHistoricalPhysicalCoverMetricJan02
import XuGap.ActualNativeRepairBallRoutes948

/-! Exact physical connected-cover inflation on the literal
finite torus. Grid spacing 2b+1 tiles a larger integer box;
touching along nearest-neighbor edges is allowed in the
original connected-cover definition. Native source candidate.
No new cover or numerical source is defined. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "NS"=>NativeSite n
local notation "Ball"=>actualHistoricalPhysicalBallJan02
local notation "CU"=>actualHistoricalCoverUnionJan02
local notation "NN"=>actualHistoricalCoverNNStepJan02

def actualHistoricalGridRadiusJan02(H b:ℕ):ℕ:=(H+1)*(2*b+1)+b
def actualHistoricalGridShiftJan02(H b:ℕ)(a:Fin 4→Fin(2*H+3)):Index:=
  fun i=>((a i).val-(H+1):ℤ)*(2*(b:ℤ)+1)
def actualHistoricalGridCentersJan02(H b:ℕ)(x:NS):Finset NS:=
  Finset.univ.image (fun a:Fin 4→Fin (2*H+3)=>torusShift x (actualHistoricalGridShiftJan02 H b a))

theorem actualHistoricalGridCentersCardJan02(H b:ℕ)(x:NS):
    (actualHistoricalGridCentersJan02 H b x).card≤(2*H+3)^4:=by
  classical
  unfold actualHistoricalGridCentersJan02
  calc
    _≤(Finset.univ:Finset (Fin 4→Fin (2*H+3))).card:=Finset.card_image_le
    _=_:=by simp [Fintype.card_pi]

theorem actualHistoricalLiftDistLeJan02(b:ℕ)(x y:NS)(v:Index)
    (hv:torusShift x v=y)(hb:∀i,|v i|≤(b:ℤ)):nativeSupDist x y≤b:=
  Nat.find_min' (existsRadius x y) ⟨v,hv,hb⟩

theorem actualHistoricalGridShiftBoundJan02(H b:ℕ)(a:Fin 4→Fin (2*H+3))(i:Fin 4):
    |actualHistoricalGridShiftJan02 H b a i|≤(((H+1)*(2*b+1):ℕ):ℤ):=by
  unfold actualHistoricalGridShiftJan02
  have h0:|((a i).val:ℤ)-(H+1)|≤(H+1:ℕ):=by
    apply abs_le.mpr
    have hi:((a i).val:ℤ)<(2*H+3:ℕ):=by exact_mod_cast (a i).isLt
    push_cast at hi ⊢
    omega
  rw [abs_mul,abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul_of_nonneg_right h0 (show 0≤(2*(b:ℤ)+1) by positivity)

/-- Every bounded integer offset in the large box has one
grid cell and remainder in [-b,b] in all four axes. -/
theorem actualHistoricalGridDivisionJan02(H b:ℕ)(v:Index)
    (hv:∀i,|v i|≤(actualHistoricalGridRadiusJan02 H b:ℤ)):
    ∃a:Fin 4→Fin (2*H+3),∃w:Index,
      v=actualHistoricalGridShiftJan02 H b a+w∧∀i,|w i|≤(b:ℤ):=by
  let S:ℕ:=2*b+1
  let R:ℕ:=actualHistoricalGridRadiusJan02 H b
  let z:=fun i=>(v i+(R:ℤ)).toNat
  have hz0(i:Fin 4):0≤v i+(R:ℤ):=by have h:=(abs_le.mp (hv i)).1; omega
  have hzcast(i:Fin 4):(z i:ℤ)=v i+R:=Int.toNat_of_nonneg (hz0 i)
  have hz(i:Fin 4):z i≤2*R:=by
    have h:=(abs_le.mp (hv i)).2
    exact_mod_cast (show (z i:ℤ)≤2*(R:ℤ) by rw [hzcast]; omega)
  have hRS:2*R+1=(2*H+3)*S:=by dsimp [R,S,actualHistoricalGridRadiusJan02];ring
  have hS:0<S:=by dsimp [S];positivity
  have hq(i:Fin 4):z i/S<2*H+3:=by
    apply (Nat.div_lt_iff_lt_mul hS).2
    rw [←hRS]
    omega
  let a:Fin 4→Fin(2*H+3):=fun i=>⟨z i/S,hq i⟩
  let w:Index:=fun i=>(z i%S:ℕ)-(b:ℤ)
  refine ⟨a,w,?_,?_⟩
  · funext i
    have hd:((z i%S:ℕ):ℤ)+(S:ℤ)*((z i/S:ℕ):ℤ)=(z i:ℤ):=by
      exact_mod_cast Nat.mod_add_div (z i) S
    have hc:=hzcast i
    dsimp [R,S,actualHistoricalGridRadiusJan02] at hd hc
    simp only [actualHistoricalGridShiftJan02,Pi.add_apply]
    change v i=((z i/S:ℕ)-(H+1):ℤ)*(2*(b:ℤ)+1)+((z i%S:ℕ)-(b:ℤ))
    dsimp [S]
    push_cast at hd hc ⊢
    nlinarith
  · intro i
    have hm:((z i%S:ℕ):ℤ)<(S:ℤ):=by exact_mod_cast Nat.mod_lt (z i) hS
    have hm0:0≤((z i%S:ℕ):ℤ):=by positivity
    dsimp [w,S] at hm ⊢
    exact abs_le.mpr (by constructor <;> omega)

/-- The finite grid union is literally one larger native ball,
including modular collisions of grid points. -/
theorem actualHistoricalGridUnionBallJan02(H b:ℕ)(x:NS):
    CU b (actualHistoricalGridCentersJan02 H b x)=Ball (actualHistoricalGridRadiusJan02 H b) x:=by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨c,hc,hy⟩:=Finset.mem_biUnion.mp hy
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hc
    have ha:=actualHistoricalLiftDistLeJan02 ((H+1)*(2*b+1)) x
      (torusShift x (actualHistoricalGridShiftJan02 H b a))
      (actualHistoricalGridShiftJan02 H b a) rfl (actualHistoricalGridShiftBoundJan02 H b a)
    have hb: nativeSupDist (torusShift x (actualHistoricalGridShiftJan02 H b a)) y≤b:=
      (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(nativeSupTriangle _ _ _).trans
      (by unfold actualHistoricalGridRadiusJan02;omega)⟩
  · intro hy
    obtain ⟨v,hv,hbv⟩:=nativeSupSpec x y
    have hvb:∀i,|v i|≤(actualHistoricalGridRadiusJan02 H b:ℤ):=fun i=>
      (hbv i).trans (by exact_mod_cast (Finset.mem_filter.mp hy).2)
    obtain ⟨a,w,he,hw⟩:=actualHistoricalGridDivisionJan02 H b v hvb
    let c:=torusShift x (actualHistoricalGridShiftJan02 H b a)
    have hc:c∈actualHistoricalGridCentersJan02 H b x:=Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    have hwc:torusShift c w=y:=by
      rw [←hv,he]
      funext i
      simp [c,torusShift,Pi.add_apply,Int.cast_add,add_assoc]
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,actualHistoricalLiftDistLeJan02 b c y w hwc hw⟩⟩

/-- Bridge the old actual connected-ball path donor to the
literal historical minimum-cover geometry (same ZMod sites,
same signed unit move, with equality orientation reversed). -/
theorem actualHistoricalBallConnectedJan02(b:ℕ)(x:NS):
    actualHistoricalCoverConnectedJan02 (Ball b x):=by
  classical
  have hTo (y:NS)(hy:y∈Ball b x):
      y∈XuGap.ActualU03NativeConnectedCoverCard948.actualSiteBall b x:=by
    obtain ⟨v,hv,hb⟩:=nativeSupSpec x y
    rw [←hv]
    exact XuGap.ActualNativeRepairProjectedPadding948.actual_ball_of_lift b x v
      (fun i=>(hb i).trans (by exact_mod_cast (Finset.mem_filter.mp hy).2))
  have hFrom (y:NS)(hy:y∈XuGap.ActualU03NativeConnectedCoverCard948.actualSiteBall b x):
      y∈Ball b x:=by
    obtain ⟨v,hv,hb⟩:=XuGap.ActualNativeRepairProjectedPadding948.actual_lift_of_ball b x y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualHistoricalLiftDistLeJan02 b x y v hv hb⟩
  intro y hy z hz
  have h:=XuGap.ActualNativeRepairBallRoutes948.actual_ball_route b x y z (hTo y hy) (hTo z hz)
  induction h with
  | refl=>exact .refl
  | tail h step ih=>
    obtain ⟨h1,h2,i,s,hs,he⟩:=step
    exact ih.tail ⟨hFrom _ h1,hFrom _ h2,i,s,hs,he.symm⟩

theorem actualHistoricalCoverReachMonoJan02(U V:Finset NS)(hUV:U⊆V)(x y:NS)
    (h:Relation.ReflTransGen (NN U) x y):
    Relation.ReflTransGen (NN V) x y:=by
  induction h with
  | refl=>exact .refl
  | tail h step ih=>
    obtain ⟨h1,h2,i,s,hs,he⟩:=step
    exact ih.tail ⟨hUV h1,hUV h2,i,s,hs,he⟩

/-- Expand every old connected-cover ball to the same larger
radius. Its union stays connected even when old balls only
touched by nearest-neighbor steps. -/
theorem actualHistoricalCoverInflatedConnectedJan02(K:Finset NS)(b B:ℕ)(hB:b≤B)
    (hOld:actualHistoricalCoverConnectedJan02 (CU b K)):
    actualHistoricalCoverConnectedJan02 (CU B K):=by
  classical
  have hUV:CU b K⊆CU B K:=by
    intro y hy
    obtain ⟨c,hc,hy⟩:=Finset.mem_biUnion.mp hy
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,((Finset.mem_filter.mp hy).2).trans hB⟩⟩
  intro y hy z hz
  obtain ⟨c,hc,hy⟩:=Finset.mem_biUnion.mp hy
  obtain ⟨d,hd,hz⟩:=Finset.mem_biUnion.mp hz
  have cOld:c∈CU b K:=Finset.mem_biUnion.mpr ⟨c,hc,by simp [actualHistoricalPhysicalBallJan02,nativeSupSelf]⟩
  have dOld:d∈CU b K:=Finset.mem_biUnion.mpr ⟨d,hd,by simp [actualHistoricalPhysicalBallJan02,nativeSupSelf]⟩
  have cBig:c∈Ball B c:=by simp [actualHistoricalPhysicalBallJan02,nativeSupSelf]
  have dBig:d∈Ball B d:=by simp [actualHistoricalPhysicalBallJan02,nativeSupSelf]
  have h1:=actualHistoricalBallConnectedJan02 B c y hy c cBig
  have h2:=hOld c cOld d dOld
  have h3:=actualHistoricalBallConnectedJan02 B d d dBig z hz
  have hcSub:Ball B c⊆CU B K:=fun u hu=>Finset.mem_biUnion.mpr ⟨c,hc,hu⟩
  have hdSub:Ball B d⊆CU B K:=fun u hu=>Finset.mem_biUnion.mpr ⟨d,hd,hu⟩
  exact (actualHistoricalCoverReachMonoJan02 _ _ hcSub _ _ h1).trans
    ((actualHistoricalCoverReachMonoJan02 _ _ hUV _ _ h2).trans
      (actualHistoricalCoverReachMonoJan02 _ _ hdSub _ _ h3))

/-- New actual witness with the original fixed radius b,
not the larger radius in the definition of the minimum. -/
theorem actualHistoricalCoverInflationJan02(H b:ℕ)(X Y:Finset NS)
    (hHalo:∀y∈Y,∃x∈X,nativeSupDist x y≤H*b):
    actualHistoricalCoverNumberJan02 b Y≤
      (2*H+3)^4*actualHistoricalCoverNumberJan02 b X:=by
  classical
  obtain ⟨K,hK,hW⟩:=actualHistoricalCoverNumberWitnessJan02 b X
    (actualHistoricalCoverAlwaysExistsJan02 b X)
  let K':=K.biUnion (actualHistoricalGridCentersJan02 H b)
  let B:=actualHistoricalGridRadiusJan02 H b
  have he:CU b K'=CU B K:=by
    ext u
    change (u∈(K.biUnion (actualHistoricalGridCentersJan02 H b)).biUnion (Ball b))↔
      u∈K.biUnion (Ball B)
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨c,⟨x,hx,hc⟩,hu⟩
      refine ⟨x,hx,?_⟩
      change u∈Ball (actualHistoricalGridRadiusJan02 H b) x
      rw [←actualHistoricalGridUnionBallJan02 H b x]
      exact Finset.mem_biUnion.mpr ⟨c,hc,hu⟩
    · rintro ⟨x,hx,hu⟩
      change u∈Ball (actualHistoricalGridRadiusJan02 H b) x at hu
      rw [←actualHistoricalGridUnionBallJan02 H b x] at hu
      obtain ⟨c,hc,hu⟩:=Finset.mem_biUnion.mp hu
      exact ⟨c,⟨x,hx,hc⟩,hu⟩
  have hB:b≤B:=by dsimp [B,actualHistoricalGridRadiusJan02];omega
  have hB2:(H+1)*b≤B:=by
    dsimp [B,actualHistoricalGridRadiusJan02]
    exact (Nat.mul_le_mul_left (H+1) (show b≤2*b+1 by omega)).trans (Nat.le_add_right _ _)
  have hY:Y⊆CU B K:=by
    intro y hy
    obtain ⟨x,hx,hxy⟩:=hHalo y hy
    obtain ⟨c,hc,hcx⟩:=Finset.mem_biUnion.mp (hW.1 hx)
    have hcb:nativeSupDist c x≤b:=(Finset.mem_filter.mp hcx).2
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(nativeSupTriangle _ _ _).trans
        (show nativeSupDist c x+nativeSupDist x y≤B by nlinarith)⟩⟩
  have hConn:=actualHistoricalCoverInflatedConnectedJan02 K b B hB hW.2
  have hWitness:actualHistoricalCoverWitnessJan02 b Y K':=by
    unfold actualHistoricalCoverWitnessJan02
    rw [he]
    exact ⟨hY,hConn⟩
  calc
    _≤K'.card:=actualHistoricalCoverNumberMinJan02 b Y K' hWitness
    _≤∑x∈K,(actualHistoricalGridCentersJan02 H b x).card:=Finset.card_biUnion_le
    _≤∑x∈K,(2*H+3)^4:=Finset.sum_le_sum fun x _=>actualHistoricalGridCentersCardJan02 H b x
    _=_:=by simp [←hK,Nat.mul_comm]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalCoverInflationJan02
