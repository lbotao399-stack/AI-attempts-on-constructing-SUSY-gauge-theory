import XuGap.ActualNativeRepairComponentRoutes948
import Mathlib.Combinatorics.SimpleGraph.Path

/-! Actual native padded repair owner admits routes of length at most
its site cardinal and hence at most μ_b times its number of marks.
Loop erasure does not insert any new path or site. -/
namespace XuGap.ActualNativeRepairSimpleRoutes948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairBallRoutes948
open XuGap.ActualNativeRepairComponentRoutes948
variable {n:ℕ}
noncomputable section

def routeGraph (S:Finset (Site n)):SimpleGraph {x:Site n // x∈S} where
  Adj x y:=x≠y ∧ nativeStepIn S x.val y.val
  symm := by intro x y h; exact ⟨Ne.symm h.1,native_step_symmetric S h.2⟩
  loopless := by intro x h; exact h.1 rfl

theorem route_reachable (S:Finset (Site n)){x y:Site n}
    (h:Relation.ReflTransGen (nativeStepIn S) x y)(hx:x∈S)(hy:y∈S):
    (routeGraph S).Reachable ⟨x,hx⟩ ⟨y,hy⟩:=by
  classical
  induction h with
  | refl=>exact SimpleGraph.Reachable.refl _
  | @tail u v _ hst ih=>
    have hu:=hst.1
    have hr:=ih hu
    by_cases huv:u=v
    · subst v
      exact hr
    · have hG:(routeGraph S).Adj ⟨u,hu⟩ ⟨v,hy⟩:=by
        refine ⟨?_,hst⟩
        intro he
        exact huv (congrArg Subtype.val he)
      exact hr.trans hG.reachable

theorem padded_component_short_route (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (u v:Site n)(hu:u∈padded b S)(hv:v∈padded b S):
    ∃ p:(routeGraph (padded b S)).Walk ⟨u,hu⟩ ⟨v,hv⟩,
      p.IsPath ∧ p.length<S.card*(2*b+1)^4:=by
  classical
  have hr:=padded_component_native_route b S hc u v hu hv
  have hR:=route_reachable (padded b S) hr hu hv
  obtain ⟨p,hp⟩:=hR.exists_isPath
  refine ⟨p,hp,?_⟩
  have hl:=hp.length_lt
  have hcard:Fintype.card {x:Site n // x∈padded b S}=(padded b S).card:=by
    exact Fintype.card_coe _
  rw [hcard] at hl
  exact hl.trans_le (actual_cover_card b S (padded b S) (by intro x hx; exact hx))

end
end XuGap.ActualNativeRepairSimpleRoutes948

#print axioms XuGap.ActualNativeRepairSimpleRoutes948.route_reachable
#print axioms XuGap.ActualNativeRepairSimpleRoutes948.padded_component_short_route
