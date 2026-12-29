import LocalProfiles

/-!
# Compatibility with the spacetime diamond of the physical interface
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}


theorem diamond_eq (x : E4) : diamond x = |x 0| + Real.sqrt (spaceSq x) := by
  unfold diamond spaceSq
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs]

theorem inside_iff (u : Test) (r : ℝ) : Inside u r ↔ InDiamond r u := by
  simp only [Inside,InDiamond,diamond_eq]

#print axioms LocalCharge.diamond_eq
#print axioms LocalCharge.inside_iff
end LocalCharge
