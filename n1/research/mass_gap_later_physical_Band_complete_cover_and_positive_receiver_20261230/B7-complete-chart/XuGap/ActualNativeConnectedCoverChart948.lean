import XuGap.ActualNativeRepairShortCycleGap948

/-! Original connected native ball-cover witness itself supplies a
chart on its whole union, even when the actual determining read is
a strict disconnected subset. Geometry only: no additional field
samples are made at covering positions. -/
namespace XuGap.ActualNativeConnectedCoverChart948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairCoverChart948
open XuGap.ActualNativeRepairShortCycleGap948
variable {n:ℕ}
noncomputable section

theorem actual_connected_cover_chart (d R:ℕ)(K:Finset (Site n))
    (hc:∀ x∈K,∀ y∈K,Relation.ReflTransGen (markJoin d K) x y)
    (hs:K.card*(2*d+1)≤R)(hR:R<n)
    (x:Site n)(hx:x∈K):
    Nonempty (CoverChart d R K ⟨x,actual_padding_self d K x hx⟩):=by
  apply actual_small_cover_chart d d R K K (by intro y hy; exact hy) hs hR
  intro y
  exact padded_component_native_route d K hc x y.val (actual_padding_self d K x hx) y.property

theorem actual_connected_cover_cycle_gap (d R:ℕ)(K:Finset (Site n))
    (hc:∀ x∈K,∀ y∈K,Relation.ReflTransGen (markJoin d K) x y)
    (hs:K.card*(2*d+1)≤R)(hR:R<n)
    (x:Site n)(hx:x∈K)(E:ℤ)(hshort:2*(R:ℤ)+E<(n:ℤ))
    (m:ℕ)(hm:0 < m)(w:ℕ→Site n)(e:Index)(he:e≠0)(hb:∀ i,|e i|≤E)
    (hstep:∀ j < m,torusShift n (w j) e=w (j+1))(hcycle:w m=w 0):
    ∃ j < m,w j∉padded d K:=by
  obtain ⟨T⟩:=actual_connected_cover_chart d R K hc hs hR x hx
  exact actual_cycle_unused_site T E hshort m hm w e he hb hstep hcycle

theorem actual_no_cover_chart_price (d R:ℕ)(K:Finset (Site n))
    (hc:∀ x∈K,∀ y∈K,Relation.ReflTransGen (markJoin d K) x y)
    (hR:R<n)(x:Site n)(hx:x∈K)
    (hn:¬Nonempty (CoverChart d R K ⟨x,actual_padding_self d K x hx⟩)):
    R<K.card*(2*d+1):=by
  by_contra! hs
  exact hn (actual_connected_cover_chart d R K hc hs hR x hx)

end
end XuGap.ActualNativeConnectedCoverChart948

#print axioms XuGap.ActualNativeConnectedCoverChart948.actual_connected_cover_chart
#print axioms XuGap.ActualNativeConnectedCoverChart948.actual_connected_cover_cycle_gap
#print axioms XuGap.ActualNativeConnectedCoverChart948.actual_no_cover_chart_price
