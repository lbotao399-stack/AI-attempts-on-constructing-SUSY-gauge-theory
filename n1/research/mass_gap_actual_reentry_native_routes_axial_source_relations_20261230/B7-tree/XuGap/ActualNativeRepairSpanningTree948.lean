import XuGap.ActualNativeRepairSimpleRoutes948
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! One native spanning tree per actual held repair component, not
an independently chosen route for every endpoint. Its complete
distinct true-edge support is bounded by the actual padded site count. -/
namespace XuGap.ActualNativeRepairSpanningTree948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairBallRoutes948
open XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeRepairSimpleRoutes948
variable {n:ℕ}
noncomputable section

theorem padded_component_connected (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (r:Site n)(hr:r∈S):
    (routeGraph (padded b S)).Connected:=by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨r,actual_padding_self b S r hr⟩,?_⟩
  intro w
  exact route_reachable _ (padded_component_native_route b S hc r w.val
    (actual_padding_self b S r hr) w.property) _ _

theorem actual_component_spanning_tree (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (r:Site n)(hr:r∈S):
    ∃ T:SimpleGraph {x:Site n // x∈padded b S},
      T≤routeGraph (padded b S) ∧ T.IsTree ∧
        Nat.card T.edgeSet+1=(padded b S).card ∧
        Nat.card T.edgeSet+1≤S.card*(2*b+1)^4:=by
  classical
  obtain ⟨T,hT,hTr⟩:=(padded_component_connected b S hc r hr).exists_isTree_le
  have hcard:=hTr.card_edgeFinset
  have he:Nat.card T.edgeSet+1=(padded b S).card:=by
    rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
    exact hcard.trans (Fintype.card_coe _)
  exact ⟨T,hT,hTr,he,he.le.trans (actual_cover_card b S (padded b S) (by intro x hx; exact hx))⟩

theorem true_tree_edge (b:ℕ)(S:Finset (Site n))
    (T:SimpleGraph {x:Site n // x∈padded b S})(hT:T≤routeGraph (padded b S))
    (u v:{x:Site n // x∈padded b S})(h:T.Adj u v):
    nativeStepIn (padded b S) u.val v.val:=(hT h).2

end
end XuGap.ActualNativeRepairSpanningTree948

#print axioms XuGap.ActualNativeRepairSpanningTree948.padded_component_connected
#print axioms XuGap.ActualNativeRepairSpanningTree948.actual_component_spanning_tree
#print axioms XuGap.ActualNativeRepairSpanningTree948.true_tree_edge
