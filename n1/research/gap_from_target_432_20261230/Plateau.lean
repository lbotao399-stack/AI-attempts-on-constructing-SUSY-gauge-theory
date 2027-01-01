import GradedCurrent
import OneClaim
import OuterChange
import StressConclusion

/-!
# One witness gives the action of every profile and the complete stress law
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix

open GoT GoT.Theory

namespace LocalStress

variable {T : Theory}

theorem all_products (s : Seed T) (w : OneWard T) : Ward T := by
  intro ρ τ r hp tp m η χ f kt _ ct _ sl n ball e
  obtain ⟨g, _, off, b, act⟩ := w ρ τ r hp tp m η kt ct sl n
  intro V h c d a
  have sep := exterior_product d m sl ball e off b
  have l := graded_left s sep V a 0
  have j := graded_right s sep V a 0
  rw [bracket_sub, sub_eq_zero] at l j
  exact ⟨l.trans (act V h c d a).1, j.trans (act V h c d a).2⟩

theorem stress_from_one : PlateauClaim := by
  intro T s w
  exact stress_from_local s (all_products s w)

end LocalStress
