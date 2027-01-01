import SeedJets.Corners

/-! Bound all four incident corners, including wraparound, without treating coincident projections as independent anchors. -/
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

theorem all_corners : slots Finset.univ (corners l m) (24*l^4) := by
  let o := AxialCopies.center l
  have h₀ := one_corner (l := l) (m := m) o (fun p => p.1) (fun _ _ e h => Prod.ext h e)
  have h₁ := one_corner (l := l) (m := m) o (fun p => advance p.1 p.2.1.1)
    (fun p q e h => Prod.ext (step_inj (by rw [e] at h; exact h)) e)
  have h₂ := one_corner (l := l) (m := m) o (fun p => advance p.1 p.2.1.2)
    (fun p q e h => Prod.ext (step_inj (by rw [e] at h; exact h)) e)
  have h₃ := one_corner (l := l) (m := m) o (fun p => advance (advance p.1 p.2.1.1) p.2.1.2)
    (fun p q e h => Prod.ext (step_inj (step_inj (by rw [e] at h; exact h))) e)
  rw [show 24*l^4 = l^4*6 + l^4*6 + (l^4*6 + l^4*6) by ring]
  have pair (f g : Plaquette (l*m) → Site (l*m))
      (hf : slots Finset.univ (fun p => {anchor (cell l m o (f p))}) (l^4*6))
      (hg : slots Finset.univ (fun p => {anchor (cell l m o (g p))}) (l^4*6)) :
      slots Finset.univ (fun p => {anchor (cell l m o (f p)),anchor (cell l m o (g p))})
        (l^4*6 + l^4*6) := by
    apply either_slot hf hg
    simp only [Finset.mem_insert,Finset.mem_singleton,imp_self,implies_true]
  apply either_slot (pair _ _ h₀ h₁) (pair _ _ h₂ h₃)
  intro p x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  simp only [incident,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl|rfl|rfl|rfl <;> simp [o]

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.all_corners
