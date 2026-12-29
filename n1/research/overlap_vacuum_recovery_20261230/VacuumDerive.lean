import VacuumClaim
import VacuumLorentz
import VacuumCharges

/-!
# The two consequences of vacuum invariance and uniqueness
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

theorem vacuum : Claim := by
  intro T s h u
  exact ⟨vacuum_lor h u, charges s h⟩

#print axioms VacuumBalance.vacuum
end VacuumBalance
