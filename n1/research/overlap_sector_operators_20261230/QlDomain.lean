import QlData

/-!
# Closures and true Hilbert adjoints of the smooth charges
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

/-- The densely defined Hilbert-space operator with the smooth domain. -/
def op (T : Theory) (A : Module.End ℂ T.U.smooth) : LinearPMap ℂ T.H T.H :=
  ⟨T.U.smooth, T.U.smooth.subtype.comp A⟩

/-- Graph invariance states both preservation of the entire domain and commutation there. -/
def Reduces (T : Theory) (B : T.H →L[ℂ] T.H) (A : LinearPMap ℂ T.H T.H) : Prop :=
  ∀ v w : T.H, (v,w) ∈ A.graph → (B v,B w) ∈ A.graph

def DomainClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → ∀ a,
    let A := op T (T.Q a)
    let C := op T (-T.Qb a)
    A.IsClosable ∧ C.IsClosable ∧ A.closure.IsClosed ∧ C.closure.IsClosed ∧
    A.closure.adjoint = C.closure ∧ C.closure.adjoint = A.closure

def ClosedClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → ∀ B : T.H →L[ℂ] T.H, Single T B → ∀ a,
    let A := (op T (T.Q a)).closure
    Reduces T B A ∧ Reduces T B A.adjoint ∧
    Reduces T B.adjoint A ∧ Reduces T B.adjoint A.adjoint

def LiftClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → ∀ z : T.H →L[ℂ] T.H, Corner T z →
    ∃! B : T.H →L[ℂ] T.H, Lifts T z B ∧ ‖B‖ = ‖z‖ ∧
      ∀ a, let A := (op T (T.Q a)).closure
           Reduces T B A ∧ Reduces T B A.adjoint

#print axioms ChargeLift.op
#print axioms ChargeLift.Reduces
#print axioms ChargeLift.DomainClaim
#print axioms ChargeLift.ClosedClaim
#print axioms ChargeLift.LiftClaim
end ChargeLift
