import StressConclusion
import StressRest

/-!
# Recovering the original SYM input with its stress field discharged
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

theorem restore (s : Seed T) (r : Rest T) (w : Ward T) : SYM T :=
  assemble s r (stress_from_local s w)

theorem exact_supply (w : Ward T) : SYM T ↔ Seed T ∧ Rest T :=
  ⟨fun u => ⟨seed_of u, rest_of u⟩, fun ⟨s, r⟩ => restore s r w⟩

#print axioms LocalStress.restore
#print axioms LocalStress.exact_supply
end LocalStress
