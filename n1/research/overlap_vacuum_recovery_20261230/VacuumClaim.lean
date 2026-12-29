import StressClaim

/-!
# The exact two vacuum clauses from translation invariance and uniqueness
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

def Claim : Prop :=
  ∀ {T : Theory}, LocalStress.Seed T → (∀ x, T.U.trans x T.Ω = T.Ω) →
    (∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}) →
    (∀ A, T.U.lor A T.Ω = T.Ω) ∧ (∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0)

#print axioms VacuumBalance.Claim
end VacuumBalance
