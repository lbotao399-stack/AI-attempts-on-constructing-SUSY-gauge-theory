import TargetThinGroups.Nonlinear

/-! Pass from individual multiplicities to the full supremum in (20), including multiplicity two. No maximizing multiplicity is selected. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def multiple (L C c J x p g h : ℝ) :=
  ⨆ n : ℕ, load L C c x n * expression J p g h

theorem multiple_le {J p g h : ℝ}
    (hl : 1 ≤ L) (j : 0 ≤ J) (u : 0 ≤ p) (s : η ≤ 1) (d : 0 ≤ η)
    (a : 0 ≤ h) (m : h ≤ η) (t : g^2 ≤ η)
    (f : ∀ n, load L C c x n * reserve J p ≤ screen c x) :
    multiple L C c J x p g h ≤ η * screen c x := by
  apply ciSup_le
  intro n
  calc
    _ ≤ load L C c x n * (reserve J p * η) :=
      mul_le_mul_of_nonneg_left (nonlin j u s d a m t) (load_pos hl).le
    _ = η * (load L C c x n * reserve J p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (f n) d

def step (L C c J x p g h v : ℝ) : Prop :=
  p * (g+h) ≤ 1/2 → v ≤ multiple L C c J x p g h

end
end TargetThinGroups

#print axioms TargetThinGroups.multiple
#print axioms TargetThinGroups.multiple_le
#print axioms TargetThinGroups.step
