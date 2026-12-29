import XuGap.ActualNativeRepairBallRoutes948

/-! Original mark graph with join radius twice the complete native route
ball radius; every padded mark component has actual native unit routes.
For §118.1 use b=k0+10, so the join radius is exactly 2k0+20. -/
namespace XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairBallIntersection948
open XuGap.ActualNativeRepairBallRoutes948
variable {n:ℕ}
noncomputable section

def markJoin (b:ℕ)(S:Finset (Site n))(x y:Site n):Prop:=
  x∈S ∧ y∈S ∧ ∃ r:Index,torusShift n x r=y ∧ ∀ i,|r i|≤(b:ℤ)+b

theorem native_route_mono {S T:Finset (Site n)}(hST:S⊆T){x y:Site n}
    (h:Relation.ReflTransGen (nativeStepIn S) x y):
    Relation.ReflTransGen (nativeStepIn T) x y:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ step ih=>
    obtain ⟨hx,hy,hs⟩:=step
    exact ih.tail ⟨hST hx,hST hy,hs⟩

theorem ball_subset_pad (b:ℕ)(S:Finset (Site n))(x:Site n)(hx:x∈S):
    actualSiteBall b x⊆padded b S:=by
  classical
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨x,hx,hy⟩

theorem mark_join_native_route (b:ℕ)(S:Finset (Site n))(x y:Site n)
    (h:markJoin b S x y):Relation.ReflTransGen (nativeStepIn (padded b S)) x y:=by
  obtain ⟨hx,hy,r,hr,hb⟩:=h
  obtain ⟨z,hxz,hyz⟩:=actual_balls_meet_of_lift b b x y r hr hb
  have hxzR:=actual_ball_route b x x z (actual_ball_self b x) hxz
  have hzyR:=actual_ball_route b y z y hyz (actual_ball_self b y)
  exact (native_route_mono (ball_subset_pad b S x hx) hxzR).trans
    (native_route_mono (ball_subset_pad b S y hy) hzyR)

theorem mark_path_native_route (b:ℕ)(S:Finset (Site n))(x y:Site n)
    (h:Relation.ReflTransGen (markJoin b S) x y):
    Relation.ReflTransGen (nativeStepIn (padded b S)) x y:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hj ih=>exact ih.trans (mark_join_native_route b S _ _ hj)

theorem padded_component_native_route (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (u v:Site n)(hu:u∈padded b S)(hv:v∈padded b S):
    Relation.ReflTransGen (nativeStepIn (padded b S)) u v:=by
  classical
  obtain ⟨x,hx,hxu⟩:=Finset.mem_biUnion.mp hu
  obtain ⟨y,hy,hyv⟩:=Finset.mem_biUnion.mp hv
  have hux:=native_route_mono (ball_subset_pad b S x hx)
    (actual_ball_route b x u x hxu (actual_ball_self b x))
  have hyvR:=native_route_mono (ball_subset_pad b S y hy)
    (actual_ball_route b y y v (actual_ball_self b y) hyv)
  exact hux.trans ((mark_path_native_route b S x y (hc x hx y hy)).trans hyvR)

end
end XuGap.ActualNativeRepairComponentRoutes948

#print axioms XuGap.ActualNativeRepairComponentRoutes948.mark_join_native_route
#print axioms XuGap.ActualNativeRepairComponentRoutes948.mark_path_native_route
#print axioms XuGap.ActualNativeRepairComponentRoutes948.padded_component_native_route
