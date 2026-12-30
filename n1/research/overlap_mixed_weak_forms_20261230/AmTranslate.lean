import AmTotal
import AmAt

/-!
# Translations on the vacuum word determine the intertwiner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem covariance (s : Seed T) {B : T.H →L[ℂ] T.H} (h : Action T B) :
    ∀ x v, B (T.U.trans x v) = T.U.trans x (B v) := by
  obtain ⟨b,a,p⟩ := h
  intro x
  have m : (fun v => B (T.U.trans x v)) = fun v => T.U.trans x (B v) := by
    apply maps s (by fun_prop) (by fun_prop)
    intro A u
    dsimp only
    have o : Fixed T T.Ω := s.vacuum_trans
    rw [p A u,← at_fixed o,p _ (at_local s x u),at_fixed a]
  exact congrFun m

#print axioms MixedVacuum.covariance
end MixedVacuum
