import BoundaryWords.LatticePeriod

/-! An exact eigenvalue of the first difference on the nonconstant part of a two-periodic sequence. The induction only intersects finitely many eventual events. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology LatticeGap
variable {tr : Trajectory} {b d k : ℕ} {F G : ℕ → ℕ → ℂ}

theorem Alternating.first (h : Alternating F) : Alternating (firstDiff F) := by
  intro j
  filter_upwards [h j,h (j+1)] with N a g
  simp only [firstDiff,show j+2+1 = j+1+2 by omega,g,a]

theorem Alternating.iter (h : Alternating F) (k j : ℕ) :
    ∀ᶠ N in atTop, iterDiff (k+1) F N j = (-2:ℂ)^k * firstDiff F N j := by
  induction k generalizing F with
  | zero => simp [iterDiff]
  | succ k ih =>
    filter_upwards [ih h.first,h j] with N g a
    rw [iterDiff,g,pow_succ]
    simp only [firstDiff,show j+1+1 = j+2 by omega,a]
    ring

theorem Alternating.bound (h : Alternating F) (k j : ℕ) :
    ∀ᶠ N in atTop, ‖firstDiff F N j‖ ≤ ‖iterDiff (k+1) F N j‖ := by
  filter_upwards [h.iter k j] with N e
  rw [e,norm_mul,norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))

#print axioms BoundaryWords.Alternating.first
#print axioms BoundaryWords.Alternating.iter
#print axioms BoundaryWords.Alternating.bound

end BoundaryWords
end
