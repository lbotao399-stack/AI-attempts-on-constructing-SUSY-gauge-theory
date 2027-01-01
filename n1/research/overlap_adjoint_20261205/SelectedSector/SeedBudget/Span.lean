import SeedBudget.Roster

/-! The diameter bound for the full decision roster follows from physical unit steps and the projection itself. -/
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

theorem corner_span (p : Plaquette (l*m)) (x : ActualNativeFaceSelectorBall851.Site m)
    (hx : x ∈ corners l m p) : dist (anchor (cell l m (center l) p.1)) x ≤ 2 := by
  have one (z : Site (l*m)) (i : Fin 4) :
      dist (anchor (cell l m (center l) z)) (anchor (cell l m (center l) (advance z i))) ≤ 1 := by
    rw [AxialCopies.cell_at,AxialCopies.cell_at]
    exact unit_step (l := l) (m := m) (z,i)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hx
  simp only [incident,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · simp
  · exact (one _ _).trans (by norm_num)
  · exact (one _ _).trans (by norm_num)
  exact (dist_triangle _ _ _).trans
    ((add_le_add (one p.1 p.2.1.1) (one _ p.2.1.2)).trans (by norm_num))

theorem profile_span (hr : 1 ≤ r) (reg : Finset (Link (l*m))) (p : Profiles l m reg) :
    ∀ x ∈ stencils l m reg p, ∀ y ∈ stencils l m reg p, dist x y ≤ 8*r := by
  rcases p with p | b | z | e | e
  · intro x hx y hy
    have e := (dist_triangle_left x y (anchor (cell l m (center l) p.1)))
    rw [dist_comm x _,dist_comm y _] at e
    linarith only [hr,e,corner_span p x hx,corner_span p y hy]
  · exact key_span hr (.inr b)
  · simp only [stencils,Finset.mem_singleton,forall_eq,dist_self]
    linarith
  · exact pair_span hr (unit_step e.val)
  exact pair_span hr (unit_step e.val)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.corner_span
#print axioms XuGap.SeedBudget.profile_span
