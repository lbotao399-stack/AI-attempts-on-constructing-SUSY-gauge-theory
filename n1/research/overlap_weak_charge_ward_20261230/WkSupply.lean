import WkWard
import WkSpecial

/-!
# Restoring the original interface with no local commutator premise
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem restore : Reduced := by
  intro T s c o j
  exact LocalCore.restore s c o (specialize (ward s c o j))

theorem recovered (j : Inputs T) :
    SYM T ↔ Seed T ∧ VacuumBalance.Core T ∧ LocalCore.Outer T :=
  ⟨fun u => ⟨LocalStress.seed_of u,VacuumBalance.core_of u,LocalCore.outer_of u⟩,
    fun ⟨s,c,o⟩ => restore s c o j⟩

#print axioms WeakWard.restore
#print axioms WeakWard.recovered
end WeakWard
