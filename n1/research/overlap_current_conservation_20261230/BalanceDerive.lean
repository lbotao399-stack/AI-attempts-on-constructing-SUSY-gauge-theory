import ChargeConservation
import StressDimension
import BalanceClaim

/-!
# Deriving both filtration bounds and conservation without assuming SYM
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem derive : Consequences := fun {_} s d =>
  ⟨current_dim s d, stress_dim s d, conserved_current s d, conserved_stress s d⟩

#print axioms CurrentBalance.derive
end CurrentBalance
