import GoT.Defs

/-!
# Supercharge inputs and the original support statement
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

structure Charges (T : Theory) : Prop where
  a_pos : 0 < T.a
  charge_star : ∀ α (v w : T.U.smooth),
    ⟪(w : T.H), (T.Qb α v : T.H)⟫_ℂ = -⟪(T.Q α w : T.H), (v : T.H)⟫_ℂ
  charge_mixed : ∀ α β, T.Q α * T.Qb β + T.Qb β * T.Q α =
    -(T.a : ℂ) • ∑ μ, pauli μ α β • T.U.P μ

def Claim : Prop := ∀ {T : Theory}, Charges T → T.U.SpectrumIn forwardCone

#print axioms SUSYCone.Charges
#print axioms SUSYCone.Claim
end SUSYCone
