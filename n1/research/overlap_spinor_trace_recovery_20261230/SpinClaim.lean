import StressClaim

/-!
# Two spinor traces imply the scalar traces and stress symmetry
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

structure SpinData (T : Theory) : Prop where
  charge_anti : ∀ α β, T.Q α * T.Q β + T.Q β * T.Q α = 0
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' =
    (2 * T.r * eps α β) • T.lamb β'
  Jb_trace : ∀ α β β', T.bi (fun μ => T.Jb μ α) β β' - T.bi (fun μ => T.Jb μ β') β α =
    (2 * T.rb * epsd α β') • T.lam β

def Consequences : Prop :=
  ∀ {T : Theory}, LocalStress.Seed T → SpinData T →
    (∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR = -(T.rb / T.a) • T.F) ∧
    (∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR = -(T.r / T.a) • T.Fb) ∧
    (∀ μ ν, T.Θ μ ν = T.Θ ν μ)

#print axioms TraceBalance.SpinData
#print axioms TraceBalance.Consequences
end TraceBalance
