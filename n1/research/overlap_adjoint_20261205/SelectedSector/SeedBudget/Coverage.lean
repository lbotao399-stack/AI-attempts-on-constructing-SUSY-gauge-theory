import SeedBudget.Typed

/-! Recover frozen coverage and inner exclusion from the very same live-link predicate. Either endpoint may have triggered freezing. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open AxialCopies (bad incident cell center)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}

local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m

theorem unit_step (e : Link (l*m)) :
    dist (projected l m (center l) e) (projected l m (center l) (terminal e)) ≤ 1 := by
  change (nativeSupDist _ _ : ℝ) ≤ 1
  exact_mod_cast OccupiedCover.span_link (l := e) (center l)

theorem coverage (hr : 1 ≤ r) (e : Link (l*m))
    (he : e ∈ PhysicalWindows.frozen l m (center l) (TreeSlice.locations l V δ fine block) tree r) :
    ∃ s, projected l m (center l) e ∈ originalFullSeedHalo851 (sites l V δ fine block) r s := by
  classical
  obtain ⟨_,y,hy,ha⟩ := Finset.mem_filter.mp he
  obtain ⟨s,hs⟩ := (location_iff _).mp hy
  refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hs,?_⟩⟩
  rcases ha with h | h
  · exact le_trans h (by linarith)
  have d : dist (projected l m (center l) (terminal e)) y ≤ 10*r := h
  exact (dist_triangle _ _ _).trans ((add_le_add (unit_step e) d).trans (by linarith))

theorem separation (x : ActualNativeFaceSelectorBall851.Site m)
    (he : ∃ e ∈ liveLinks l m (center l) (TreeSlice.locations l V δ fine block) tree r,
      dist (projected l m (center l) e) x ≤ 8*r)
    (s : Seeds l V δ fine block) (y : ActualNativeFaceSelectorBall851.Site m)
    (hy : y ∈ sites l V δ fine block s) :
    2*r < dist x y := by
  obtain ⟨e,he,hx⟩ := he
  have h : 10*r < dist (projected l m (center l) e) y :=
    (PhysicalWindows.endpoints he ((location_iff _).mpr ⟨s,hy⟩)).1
  linarith only [hx,h,dist_triangle (projected l m (center l) e) x y]

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.unit_step
#print axioms XuGap.SeedBudget.coverage
#print axioms XuGap.SeedBudget.separation
