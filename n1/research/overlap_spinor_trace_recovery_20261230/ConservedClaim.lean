import TraceClaim

/-!
# The two local currents and the stress tensor, with only spinor traces as inputs
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

def Conserved : Prop :=
  ∀ {T : Theory}, Seed T → Core T → SpinData T →
    (∀ a, ∑ μ, T.der μ (T.J μ a) = 0) ∧
    (∀ a, ∑ μ, T.der μ (T.Jb μ a) = 0) ∧
    (∀ ν, ∑ μ, T.der μ (T.Θ μ ν) = 0)

#print axioms TraceBalance.Conserved
end TraceBalance
