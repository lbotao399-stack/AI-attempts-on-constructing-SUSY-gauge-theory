import XuGap.ActualU03TypedSeedRoster948

/-! The actual 500r seed-owner support, not a numerical nonzero pattern.
The graph vertices are the three literal physical seed types and only
selected seeds belong to the graph. -/
namespace XuGap.ActualU03SeedComponentOwner948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualU03TypedSeedRoster948
variable {L n:ℕ} [NeZero n] [NeZero (L*n)]
noncomputable section

def seedEdge (b:ℕ)(S:Finset (TypedSeed L n))(a c:TypedSeed L n):Prop:=
  a∈S ∧ c∈S ∧ ¬Disjoint (seedHalo b a) (seedHalo b c)

def seedComponent (b:ℕ)(S:Finset (TypedSeed L n))(a:TypedSeed L n):Finset (TypedSeed L n):=
  by
    classical
    exact S.filter fun c=>Relation.ReflTransGen (seedEdge b S) a c

def ownerSupport (b:ℕ)(C:Finset (TypedSeed L n)):Finset (Site n):=
  C.biUnion (seedHalo b)

theorem seed_edge_symm (b:ℕ)(S:Finset (TypedSeed L n)){a c:TypedSeed L n}
    (h:seedEdge b S a c):seedEdge b S c a:=by
  obtain ⟨ha,hc,hd⟩:=h
  exact ⟨hc,ha,fun h=>hd h.symm⟩

theorem seed_reach_symm (b:ℕ)(S:Finset (TypedSeed L n)){a c:TypedSeed L n}
    (h:Relation.ReflTransGen (seedEdge b S) a c):
    Relation.ReflTransGen (seedEdge b S) c a:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ h ih=>exact (Relation.ReflTransGen.single (seed_edge_symm b S h)).trans ih

theorem seed_component_eq_of_reach (b:ℕ)(S:Finset (TypedSeed L n)){a c:TypedSeed L n}
    (h:Relation.ReflTransGen (seedEdge b S) a c):
    seedComponent b S a=seedComponent b S c:=by
  classical
  ext x
  simp only [seedComponent,Finset.mem_filter]
  constructor
  · rintro ⟨hx,hr⟩
    exact ⟨hx,(seed_reach_symm b S h).trans hr⟩
  · rintro ⟨hx,hr⟩
    exact ⟨hx,h.trans hr⟩

theorem owner_support_disjoint_of_ne (b:ℕ)(S:Finset (TypedSeed L n)){a c:TypedSeed L n}
    (h:seedComponent b S a≠seedComponent b S c):
    Disjoint (ownerSupport b (seedComponent b S a)) (ownerSupport b (seedComponent b S c)):=by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a',ha',hax⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨c',hc',hcx⟩:=Finset.mem_biUnion.mp hy
  obtain ⟨ha,har⟩:=Finset.mem_filter.mp ha'
  obtain ⟨hc,hcr⟩:=Finset.mem_filter.mp hc'
  have he:seedEdge b S a' c':=⟨ha,hc,fun hd=>Finset.disjoint_left.mp hd hax hcx⟩
  exact h (seed_component_eq_of_reach b S (har.trans ((Relation.ReflTransGen.single he).trans (seed_reach_symm b S hcr))))

theorem actual_owner_contains_seed_halo (b:ℕ)(S:Finset (TypedSeed L n))(a:TypedSeed L n)
    (ha:a∈S):seedHalo b a⊆ownerSupport b (seedComponent b S a):=by
  classical
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,Relation.ReflTransGen.refl⟩,hx⟩

theorem actual_required_region_subset (b d:ℕ)(C:Finset (TypedSeed L n))(hd:d≤500*b):
    (C.biUnion fun a=>padded d (seedSites a))⊆ownerSupport b C:=by
  classical
  intro x hx
  obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨y,hy,hxy⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨r,hr,hb⟩:=actual_lift_of_ball d y x hxy
  have ht:∀ i,|r i|≤((500*b:ℕ):ℤ):=fun i=>(hb i).trans (by exact_mod_cast hd)
  have hx':x∈actualSiteBall (500*b) y:=by rw [←hr]; exact actual_ball_of_lift (500*b) y r ht
  exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr ⟨y,hy,hx'⟩⟩

end
end XuGap.ActualU03SeedComponentOwner948
#print axioms XuGap.ActualU03SeedComponentOwner948.seed_component_eq_of_reach
#print axioms XuGap.ActualU03SeedComponentOwner948.owner_support_disjoint_of_ne
#print axioms XuGap.ActualU03SeedComponentOwner948.actual_owner_contains_seed_halo
#print axioms XuGap.ActualU03SeedComponentOwner948.actual_required_region_subset
