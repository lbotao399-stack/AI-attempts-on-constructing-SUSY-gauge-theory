import CoreClaim

/-!
# Momentum words and a countable enumeration
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

def monomial (U : PoincareRep H) (l : List (Fin 4)) : Module.End ℂ U.smooth :=
  (l.map U.P).prod

omit [CompleteSpace H] in
theorem monomial_mem (U : PoincareRep H) (l : List (Fin 4)) :
    monomial U l ∈ Algebra.adjoin ℂ (Set.range U.P) := by
  induction l with
  | nil => exact one_mem _
  | cons i l ih =>
    change U.P i * monomial U l ∈ _
    exact mul_mem (Algebra.subset_adjoin (Set.mem_range_self i)) ih

def enumerate (n : ℕ) : List (Fin 4) :=
  (Encodable.decode n : Option (List (Fin 4))).getD []

theorem surj : Function.Surjective enumerate := by
  intro l
  refine ⟨Encodable.encode l,?_⟩
  simp [enumerate]

#print axioms LocalCore.monomial
#print axioms LocalCore.monomial_mem
#print axioms LocalCore.enumerate
#print axioms LocalCore.surj
end LocalCore
