import BoundaryWords.Growth

/-! Forward differences of finite sequences at each cutoff. Their order is independent of the cutoff and their bounds are uniform in the starting offset. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology LatticeGap
variable {tr : Trajectory} {b d k : ℕ} {F G : ℕ → ℕ → ℂ}

def firstDiff (F : ℕ → ℕ → ℂ) (N j : ℕ) : ℂ := F N (j+1) - F N j

def iterDiff : ℕ → (ℕ → ℕ → ℂ) → (ℕ → ℕ → ℂ)
  | 0,F => F
  | k+1,F => iterDiff k (firstDiff F)

theorem iter_add (k : ℕ) (F G : ℕ → ℕ → ℂ) : iterDiff k (F+G) = iterDiff k F + iterDiff k G := by
  induction k generalizing F G with
  | zero => rfl
  | succ k ih =>
    have t : firstDiff (F+G) = firstDiff F + firstDiff G := by
      funext N j
      simp only [firstDiff,Pi.add_apply]
      abel
    rw [iterDiff,t,ih,iterDiff,iterDiff]

def Gain (tr : Trajectory) (b d : ℕ) (F : ℕ → ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ j,
    ‖F N j‖ ≤ C * (scale tr N ^ b * (tr.a N)^d)

theorem Gain.add (h : Gain tr b d F) (g : Gain tr b d G) : Gain tr b d (F+G) := by
  obtain ⟨C,c,e⟩ := h
  obtain ⟨D,r,f⟩ := g
  refine ⟨C+D,add_nonneg c r,?_⟩
  filter_upwards [e,f] with N e f j
  rw [Pi.add_apply,Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (e j) (f j))

theorem iter_nil (tr : Trajectory) (b d k : ℕ) :
    Gain tr b d (iterDiff k 0) := by
  have t : iterDiff k 0 = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : firstDiff 0 = 0 := by funext N j; simp [firstDiff]
      rw [iterDiff,e,ih]
  exact ⟨0,le_rfl,Eventually.of_forall fun N j => by simp [t]⟩

#print axioms BoundaryWords.firstDiff
#print axioms BoundaryWords.iterDiff
#print axioms BoundaryWords.iter_add
#print axioms BoundaryWords.Gain
#print axioms BoundaryWords.Gain.add
#print axioms BoundaryWords.iter_nil

end BoundaryWords
end
