import SectorGap.Mesh
import Mathlib.Topology.Sequences

/-!
# Tracking endpoints and arbitrary cell selections
-/

noncomputable section
open Set Filter Topology
namespace SectorGap.EnergyGrid
variable {l r x : ℝ}

theorem track (hlr : l < r) (h : x ∈ Icc l r) :
    ∃ k : ℕ → ℕ, (∀ N, k N ≤ N) ∧ Tendsto (fun N => node l r N (k N)) atTop (𝓝 x) := by
  rcases h.1.eq_or_lt with h₁|h₁
  · subst x
    exact ⟨fun _ => 0, Nat.zero_le, by simpa [node] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => l) atTop (𝓝 l))⟩
  rcases h.2.eq_or_lt with h₂|h₂
  · subst x
    refine ⟨id,fun _ => le_rfl,?_⟩
    have a : Tendsto (fun N => r - width l r N) atTop (𝓝 r) := by
      simpa using (width_zero l r).const_sub r
    refine a.congr fun n => ?_
    dsimp [node]
    have t := end_width l r n
    rw [add_mul,one_mul] at t
    linarith
  exact follow ⟨h₁,h₂⟩

theorem select (hlr : l < r) {c k : ℕ → ℕ} (hk : ∀ j, k j ≤ c j) :
    ∃ x ∈ Icc l r, ∃ d : ℕ → ℕ, StrictMono d ∧
      Tendsto (fun j => node l r (c (d j)) (k (d j))) atTop (𝓝 x) := by
  have ht : ∀ j, node l r (c j) (k j) ∈ Icc l r := by
    intro j
    obtain ⟨a,b,u⟩ := cell hlr (hk j)
    exact ⟨a,b.le.trans u⟩
  exact isCompact_Icc.tendsto_subseq ht

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.track
#print axioms SectorGap.EnergyGrid.select
