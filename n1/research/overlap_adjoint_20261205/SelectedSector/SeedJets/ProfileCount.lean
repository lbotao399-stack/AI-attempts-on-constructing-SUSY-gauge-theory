import SeedJets.SquareCount

/-! Count both separate regular-link profiles, all coverage decisions and each noise and fine partition row at the query site. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist Index)
open AxialCopies (bad incident cell)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open Filter Topology WickJets
open ActualNativeSignedRootedPredictor851 (retreat retreat_advance)
open Guarded (unique_site anchor_injective offset)
open AxialCopies (cell_at)

theorem profile_count (reg : Finset (Link (l*m))) :
    slots Finset.univ (stencils l m reg) (41*l^4 + 9) := by
  have pair := subslots (paired_slots (l := l) (m := m) (AxialCopies.center l))
    (fun i : ↥reg => i.val) Subtype.val_injective
  have bond := subslots (key_slots (m := m)) Sum.inr Sum.inr_injective
  rw [show 41*l^4 + 9 = 24*l^4 + (9 + (l^4 + (l^4*4+l^4*4 + (l^4*4+l^4*4)))) by ring]
  exact both all_corners (both bond (both (site_slots (AxialCopies.center l)) (both pair pair)))

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.profile_count
