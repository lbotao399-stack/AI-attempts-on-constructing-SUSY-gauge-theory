import QlDomain

/-!
# Closed domains detected by local tests and local cores
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

/-- The test against compact words is necessary and sufficient for the full closed graph. -/
def TestClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → ∀ a,
    let A := (op T (T.Q a)).closure
    ∀ u w : T.H,
      ((u,w) ∈ A.graph ↔ ∀ v ∈ T.localVectors,
        ⟪(v : T.H),w⟫_ℂ = -⟪(T.Qb a v : T.H),u⟫_ℂ) ∧
      ((u,w) ∈ A.adjoint.graph ↔ ∀ v ∈ T.localVectors,
        ⟪(v : T.H),w⟫_ℂ = ⟪(T.Q a v : T.H),u⟫_ℂ)

def CoreClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → ∀ a,
    let A := (op T (T.Q a)).closure
    let W := T.localVectors.map T.U.smooth.subtype
    A.HasCore W ∧ A.adjoint.HasCore W

#print axioms ChargeLift.TestClaim
#print axioms ChargeLift.CoreClaim
end ChargeLift
