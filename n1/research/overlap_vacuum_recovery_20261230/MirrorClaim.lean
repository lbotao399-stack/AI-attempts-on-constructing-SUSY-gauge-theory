import StressClaim

/-!
# Additional adjoint data for the mirror nonvanishing implication
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace VacuumBalance
variable {T : Theory}

structure AdjointData (T : Theory) : Prop where
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  φ_star : ∃ c : ℂ, T.star T.φ = c • T.φb

def MirrorClaim : Prop :=
  ∀ {T : Theory}, LocalStress.Seed T → AdjointData T → T.F ≠ 0 → T.Fb ≠ 0

#print axioms VacuumBalance.AdjointData
#print axioms VacuumBalance.MirrorClaim
end VacuumBalance
