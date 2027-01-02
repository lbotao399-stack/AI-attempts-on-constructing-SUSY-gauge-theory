import SeedBudget.Geometry

/-! No owner counts or support separation are supplied. The stencil witness is an active link in the original potential read set. -/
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
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
variable {F B C K A H : Type} [Fintype H]
variable (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]

structure Near (l : ℕ) [NeZero l] (V : Config m) (δ : ℝ) (fine : Finset (Plaquette (l*m)))
    (block : Finset (Link m)) (tree : Finset (Link (l*m))) (r : ℝ) (d : Anchors m F B C K A H) :
    Prop where
  weights : ∀ i, 0 ≤ d.w i
  sum : ∑ i, d.w i = 1
  reach : ∀ i p, d.selected i p = true → ∃ e ∈ regular l V δ fine block tree r,
    dist (projected l m (center l) e) (d.affine i p) ≤ 8*r

theorem placed (J T : Type) [Fintype J] [Fintype T] (hr : 1 ≤ r)
    (near : Near l V δ fine block tree r d) :
    Placement (geometry l V δ fine block tree r d) (rates l s J T) := by
  refine ⟨torus_volume m,four,frozen_slots (center l) _,paired_slots (center l),key_slots,
    ?_,coverage hr,near.weights,near.sum,?_⟩
  · rintro (u | e | i | p)
    · simp only [ActualOwnerGeometry.anchors,physicalMandatoryAnchors,Sum.elim_inl,
        Finset.mem_singleton,forall_eq,dist_self]
      change 0 ≤ 8*r
      linarith
    · exact pair_span hr (unit_step e)
    · exact key_span hr i
    exact profile_span hr _ p
  exact fun i p h => separation _ (near.reach i p h)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Near
#print axioms XuGap.SeedBudget.placed
