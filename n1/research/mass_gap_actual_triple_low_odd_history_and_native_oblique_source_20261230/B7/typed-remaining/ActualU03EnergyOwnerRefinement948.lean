import XuGap.ActualU03SeedComponentOwner948

/-! Original energy seed components of §10.2 are joined at distance
20r between TRUE incident vertices. This relation refines the exact
500r integration owner, so no energy seed component or its genuine
required neighborhood is split by an integration owner. -/
namespace XuGap.ActualU03EnergyOwnerRefinement948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948 XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualU03TypedSeedRoster948 XuGap.ActualU03SeedComponentOwner948
variable {L n:ℕ} [NeZero n] [NeZero (L*n)]
noncomputable section

def energyJoin (b:ℕ)(S:Finset (TypedSeed L n))(a c:TypedSeed L n):Prop:=
  a∈S ∧ c∈S ∧ ∃ x∈seedSites a,∃ y∈seedSites c,
    ∃ r:Index,torusShift n x r=y ∧ ∀ i, |r i|≤((20*b:ℕ):ℤ)

def energyComponent (b:ℕ)(S:Finset (TypedSeed L n))(a:TypedSeed L n):Finset (TypedSeed L n):=by
  classical
  exact S.filter fun c=>Relation.ReflTransGen (energyJoin b S) a c

theorem actual_energy_join_owner (b:ℕ)(S:Finset (TypedSeed L n)){a c:TypedSeed L n}
    (h:energyJoin b S a c):seedEdge b S a c:=by
  classical
  obtain ⟨ha,hc,x,hx,y,hy,r,hr,hb⟩:=h
  have hh:∀ i,|r i|≤((500*b:ℕ):ℤ):=fun i=>(hb i).trans (by exact_mod_cast (show 20*b≤500*b by omega))
  have hba:y∈actualSiteBall (500*b) x:=by rw [←hr]; exact actual_ball_of_lift (500*b) x r hh
  have hp:y∈seedHalo b a:=Finset.mem_biUnion.mpr ⟨x,hx,hba⟩
  have hq:y∈seedHalo b c:=actual_seed_site_in_halo b c y hy
  exact ⟨ha,hc,fun hd=>Finset.disjoint_left.mp hd hp hq⟩

theorem actual_energy_reach_owner (b:ℕ)(S:Finset (TypedSeed L n)){a c:TypedSeed L n}
    (h:Relation.ReflTransGen (energyJoin b S) a c):
    Relation.ReflTransGen (seedEdge b S) a c:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ he ih=>exact ih.tail (actual_energy_join_owner b S he)

theorem actual_energy_component_inside_owner (b:ℕ)(S:Finset (TypedSeed L n))(a:TypedSeed L n):
    energyComponent b S a⊆seedComponent b S a:=by
  classical
  intro c hc
  obtain ⟨hs,hr⟩:=Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨hs,actual_energy_reach_owner b S hr⟩

theorem actual_energy_required_halo_inside_owner (b d:ℕ)(S:Finset (TypedSeed L n))
    (a:TypedSeed L n)(hd:d≤500*b):
    (energyComponent b S a).biUnion (fun c=>padded d (seedSites c)) ⊆
      ownerSupport b (seedComponent b S a):=by
  classical
  intro x hx
  obtain ⟨c,hc,hx⟩:=Finset.mem_biUnion.mp hx
  have hc':c∈seedComponent b S a:=actual_energy_component_inside_owner b S a hc
  exact actual_required_region_subset b d (seedComponent b S a) hd
    (Finset.mem_biUnion.mpr ⟨c,hc',hx⟩)

end
end XuGap.ActualU03EnergyOwnerRefinement948
#print axioms XuGap.ActualU03EnergyOwnerRefinement948.actual_energy_join_owner
#print axioms XuGap.ActualU03EnergyOwnerRefinement948.actual_energy_component_inside_owner
#print axioms XuGap.ActualU03EnergyOwnerRefinement948.actual_energy_required_halo_inside_owner
