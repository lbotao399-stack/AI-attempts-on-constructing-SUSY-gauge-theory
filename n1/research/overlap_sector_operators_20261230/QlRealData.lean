import QlDomain

/-!
# Hermitian spinor combinations and the common kernel
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

/-- For a complex spinor c this is T(c) + T(c)* on smooth vectors.
Taking i • c gives i (T(c) - T(c)*). The dotted row has the opposite sign. -/
def realCharge (T : Theory) (c : Fin 2 → ℂ) : Module.End ℂ T.U.smooth :=
  ∑ a, (c a • T.Q a + conj (c a) • (-T.Qb a))

def RealClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → ∀ c : Fin 2 → ℂ,
    let S := op T (realCharge T c)
    S.IsClosable ∧ S.closure.IsClosed ∧ S.closure.adjoint = S.closure ∧
    S.closure.HasCore (T.localVectors.map T.U.smooth.subtype) ∧
    (∀ v ∈ T.localVectors, realCharge T c v ∈ T.localVectors) ∧
    ∀ B : T.H →L[ℂ] T.H, Single T B →
      Reduces T B S.closure ∧ Reduces T B.adjoint S.closure

def KernelClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → T.a ≠ 0 → ∀ v : T.H,
    Fixed T v ↔ ∀ a,
      let A := (op T (T.Q a)).closure
      (v,0) ∈ A.graph ∧ (v,0) ∈ A.adjoint.graph

#print axioms ChargeLift.realCharge
#print axioms ChargeLift.RealClaim
#print axioms ChargeLift.KernelClaim
end ChargeLift
