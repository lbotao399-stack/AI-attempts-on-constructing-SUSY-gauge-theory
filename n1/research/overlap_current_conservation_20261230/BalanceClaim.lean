import BalanceData

/-!
# Three consequences of the reduced current data
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

def Consequences : Prop :=
  ∀ {T : Theory}, Seed T → Data T →
    (∀ μ α, T.J μ α ∈ T.dim 7 ∧ T.Jb μ α ∈ T.dim 7) ∧
    (∀ μ ν, T.Θ μ ν ∈ T.dim 8) ∧
    (∀ α, ∑ μ, T.der μ (T.J μ α) = 0) ∧
    (∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0)

#print axioms CurrentBalance.Consequences
end CurrentBalance
