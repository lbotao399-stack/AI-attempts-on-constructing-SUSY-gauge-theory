import XuGap.ActualNativeConnectedCoverChart948

/-! Original connected cover permits overlap OR nearest-neighbour
contact of balls. Enlarge each radius d only to d+1 for chart geometry;
the number of balls is unchanged and no physical query is added. -/
namespace XuGap.ActualNativeContactCoverChart948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairCoverChart948
open XuGap.ActualNativeConnectedCoverChart948
variable {n:ℕ}
noncomputable section

def contactJoin (d:ℕ)(K:Finset (Site n))(x y:Site n):Prop:=
  x∈K ∧ y∈K ∧ ∃ r:Index,torusShift n x r=y ∧ ∀ i,|r i|≤(d:ℤ)+d+1

theorem contact_join_enlarge (d:ℕ)(K:Finset (Site n)){x y:Site n}
    (h:contactJoin d K x y):markJoin (d+1) K x y:=by
  obtain ⟨hx,hy,r,hr,hb⟩:=h
  refine ⟨hx,hy,r,hr,?_⟩
  intro i; exact (hb i).trans (by omega)

theorem contact_path_enlarge (d:ℕ)(K:Finset (Site n)){x y:Site n}
    (h:Relation.ReflTransGen (contactJoin d K) x y):
    Relation.ReflTransGen (markJoin (d+1) K) x y:=by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ hj ih=>exact ih.tail (contact_join_enlarge d K hj)

theorem actual_ball_radius_mono (d e:ℕ)(h:d≤e)(x:Site n):
    actualSiteBall d x⊆actualSiteBall e x:=by
  intro y hy
  obtain ⟨r,hr,hb⟩:=actual_lift_of_ball d x y hy
  rw [←hr]
  exact actual_ball_of_lift e x r (fun i=>(hb i).trans (by exact_mod_cast h))

theorem actual_pad_radius_mono (d e:ℕ)(h:d≤e)(K:Finset (Site n)):
    padded d K⊆padded e K:=by
  classical
  intro y hy
  obtain ⟨x,hx,hxy⟩:=Finset.mem_biUnion.mp hy
  exact Finset.mem_biUnion.mpr ⟨x,hx,actual_ball_radius_mono d e h x hxy⟩

theorem actual_contact_cover_chart (d R:ℕ)(K:Finset (Site n))
    (hc:∀ x∈K,∀ y∈K,Relation.ReflTransGen (contactJoin d K) x y)
    (hs:K.card*(2*(d+1)+1)≤R)(hR:R<n)
    (x:Site n)(hx:x∈K):
    Nonempty (CoverChart (d+1) R K ⟨x,actual_padding_self (d+1) K x hx⟩):=
  actual_connected_cover_chart (d+1) R K
    (fun x hx y hy=>contact_path_enlarge d K (hc x hx y hy)) hs hR x hx

theorem actual_contact_cover_cycle_gap (d R:ℕ)(K:Finset (Site n))
    (hc:∀ x∈K,∀ y∈K,Relation.ReflTransGen (contactJoin d K) x y)
    (hs:K.card*(2*(d+1)+1)≤R)(hR:R<n)
    (x:Site n)(hx:x∈K)(E:ℤ)(hshort:2*(R:ℤ)+E<(n:ℤ))
    (m:ℕ)(hm:0 < m)(w:ℕ→Site n)(e:Index)(he:e≠0)(hb:∀ i,|e i|≤E)
    (hstep:∀ j < m,torusShift n (w j) e=w (j+1))(hcycle:w m=w 0):
    ∃ j < m,w j∉padded d K:=by
  obtain ⟨j,hj,hout⟩:=actual_connected_cover_cycle_gap (d+1) R K
    (fun x hx y hy=>contact_path_enlarge d K (hc x hx y hy)) hs hR x hx E hshort m hm w e he hb hstep hcycle
  exact ⟨j,hj,fun h=>hout (actual_pad_radius_mono d (d+1) (by omega) K h)⟩

end
end XuGap.ActualNativeContactCoverChart948

#print axioms XuGap.ActualNativeContactCoverChart948.contact_path_enlarge
#print axioms XuGap.ActualNativeContactCoverChart948.actual_pad_radius_mono
#print axioms XuGap.ActualNativeContactCoverChart948.actual_contact_cover_chart
#print axioms XuGap.ActualNativeContactCoverChart948.actual_contact_cover_cycle_gap
