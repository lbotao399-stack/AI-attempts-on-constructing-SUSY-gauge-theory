import LatticeGap.Checks.Expect
import LatticeGap.Checks.Traj
import LatticeGap.Checks.Null
import LatticeGap.Checks.Mean
import LatticeGap.Checks.Tube
import LatticeGap.Checks.Excited
import LatticeGap.Checks.NotZero

/-!
# Checks of the statement

These lemmas say that `IsLatticeLimit` and `Final` cannot be satisfied by certain cheats. They do not
say that a limit exists.
-/

open scoped InnerProductSpace
open MeasureTheory Filter GoT

namespace LatticeGap

/-- In the target almost every vacuum has a state orthogonal to the vacuum vector, so the gap is not
an empty claim. -/
theorem excited_of_good {tr : Trajectory} {R : Renormalization tr} {v : Vacua}
    (h : IsLatticeLimit R v) (hg : ∀ᵐ l ∂v.μ, Good (v.T l)) :
    ∀ᵐ l ∂v.μ, ∃ w : (v.T l).U.smooth, w ≠ 0 ∧
      ⟪((v.T l).Ω : (v.T l).H), (w : (v.T l).H)⟫_ℂ = 0 := by
  filter_upwards [null_strict h, hg] with l ⟨V, _, hV⟩ hl
  exact exists_excited hl.wightman hl.no_number ⟨_, hV⟩

end LatticeGap

#print axioms LatticeGap.expect_rows
#print axioms LatticeGap.Trajectory.sites_unbounded
#print axioms LatticeGap.trajectory_massless
#print axioms LatticeGap.renormalization_nonempty
#print axioms LatticeGap.labelDim_finite
#print axioms LatticeGap.null_strict
#print axioms LatticeGap.mean_corr_unique
#print axioms LatticeGap.corr_unique
#print axioms LatticeGap.excited_of_good
