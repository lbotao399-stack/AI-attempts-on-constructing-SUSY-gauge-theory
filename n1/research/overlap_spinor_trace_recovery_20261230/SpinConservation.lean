import ConservedClaim
import BarConservation

/-!
# Conservation for the two currents and the stress tensor
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem conserved : Conserved := by
  intro T s c p
  have d := input s c p
  exact ⟨CurrentBalance.conserved_current s d, bar_conserved s d p,
    CurrentBalance.conserved_stress s d⟩

#print axioms TraceBalance.conserved
end TraceBalance
