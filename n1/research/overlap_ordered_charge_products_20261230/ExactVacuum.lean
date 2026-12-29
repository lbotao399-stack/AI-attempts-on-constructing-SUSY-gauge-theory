import VacuumTest
import LocalCore

/-!
# Necessity and sufficiency of vanishing on the vacuum

Here the approximants and profiles are unrestricted. One only assumes
exact eventual graded locality of the error on each fixed field.
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {n : I → ℕ} {B r : I → ℝ} {S : Set (I → Test)}

theorem core_iff (h : Rules T) {X : Family I T.U.smooth}
    (loc : Stabilizes T f (fixed I) X) :
    (∀ v ∈ T.localVectors, (graph T).Vanish f (fun i => X i v)) ↔
    (graph T).Vanish f (fun i => X i T.Ω) := by
  refine ⟨fun a => a _ (vacuum_local T), fun a v hv => ?_⟩
  obtain ⟨D, hd, rfl⟩ := represent hv
  exact (vacuum_iff T.Ω (fixed_growth h) loc.slide).mpr a _ (hd I)

#print axioms LocalCharge.core_iff
end LocalCharge
