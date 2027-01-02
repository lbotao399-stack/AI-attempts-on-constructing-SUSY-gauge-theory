import RareIntegral.Actual

/-! The lattice maximum distance gives a fourth power ball bound at every real radius, including periods smaller than the diameter. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open ActualNativeFaceSelectorBall851 OccupiedCover
variable {n : ℕ} [NeZero n]

abbrev torus (n : ℕ) [NeZero n] : PseudoMetricSpace (Site n) where
  dist x y := nativeSupDist x y
  dist_self x := by exact_mod_cast distance_self x
  dist_comm x y := by exact_mod_cast distance_symm x y
  dist_triangle x y z := by exact_mod_cast distance_add x y z

def volume (Y : Type) [Fintype Y] [PseudoMetricSpace Y] : Prop :=
  ∀ (x : Y) (R : ℝ), 0 ≤ R →
    (((Finset.univ.filter (fun y => dist y x ≤ R)).card : ℕ) : ℝ) ≤ (2*R+1)^4

theorem volume_of_distance [PseudoMetricSpace (Site n)]
    (h : ∀ x y : Site n, dist x y = (nativeSupDist x y : ℝ)) :
    volume (Site n) := by
  intro x R hR
  have inc : (Finset.univ.filter (fun y => dist y x ≤ R)) ⊆ actualSiteBall ⌊R⌋₊ x := by
    intro y hy
    apply in_ball.mpr
    apply Nat.le_floor
    rw [← h,dist_comm]
    exact (Finset.mem_filter.mp hy).2
  have hc := (Finset.card_le_card inc).trans (ballCard _ _)
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  push_cast
  gcongr
  exact Nat.floor_le hR

theorem torus_volume (n : ℕ) [NeZero n] :
    letI := torus n
    volume (Site n) := by
  letI := torus n
  exact volume_of_distance (fun _ _ => rfl)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.torus
#print axioms XuGap.SeedBudget.volume
#print axioms XuGap.SeedBudget.volume_of_distance
#print axioms XuGap.SeedBudget.torus_volume
