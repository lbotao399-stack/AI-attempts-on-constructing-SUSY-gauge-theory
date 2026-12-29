import XuGap.ActualNativeContactCoverChart948
import XuGap.ActualStationaryShortChartPhysicalForward944

/-! The new actual connected-cover chart supplies the very same
RootedShortChart used by the old strict fundamental physical forward
query and common-lift carrier. No separately chosen phase/lift. -/
namespace XuGap.ActualNativeCoverPhysicalChart948
open scoped BigOperators
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairCoverChart948
open XuGap.ActualNativeContactCoverChart948
open XuGap.ActualStationaryFixedPeriodShortChart948
open XuGap.ActualStationaryShortChartPhysicalForward944
variable {n:ℕ}
noncomputable section

def physicalRootedChart {d R:ℕ}{K:Finset (Site n)}{x:OwnerSite d K}
    (T:CoverChart d R K x):
    RootedShortChart x.val (fun y:OwnerSite d K=>y.val) (4*(R:ℝ)) where
  p := T.lift
  endpoint := T.endpoint
  radius := by
    intro y
    unfold indexLength
    calc
      _ ≤ ∑ i:Fin 4,(R:ℝ):=Finset.sum_le_sum (fun i _=>by
        have h: |T.lift y i|≤(R:ℤ):=(T.bound y i).le
        exact_mod_cast h)
      _ = _:=by simp

theorem actual_contact_physical_rooted_chart (d R:ℕ)(K:Finset (Site n))
    (hc:∀ x∈K,∀ y∈K,Relation.ReflTransGen (contactJoin d K) x y)
    (hs:K.card*(2*(d+1)+1)≤R)(hR:R<n)
    (x:Site n)(hx:x∈K):
    Nonempty (RootedShortChart x (fun y:OwnerSite (d+1) K=>y.val) (4*(R:ℝ))):=by
  obtain ⟨T⟩:=actual_contact_cover_chart d R K hc hs hR x hx
  exact ⟨physicalRootedChart T⟩

end
end XuGap.ActualNativeCoverPhysicalChart948

#print axioms XuGap.ActualNativeCoverPhysicalChart948.physicalRootedChart
#print axioms XuGap.ActualNativeCoverPhysicalChart948.actual_contact_physical_rooted_chart
