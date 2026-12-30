import VcMaxClaim

/-!
# Finite simultaneous weak and strong approximation by compressed polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


def Gen (T : Theory) (E : T.H → T.U.smooth) (z : T.H →L[ℂ] T.H) : Prop :=
  ∃ A ∈ localPoly T, ∀ v : T.H, z v = (E (A (E v)) : T.H)

/-- The algebraic hull, with identity the invariant projection on the supported space. -/
def Poly (T : Theory) (E : T.H → T.U.smooth) (z : T.H →L[ℂ] T.H) : Prop :=
  ∀ P : (T.H →L[ℂ] T.H) → Prop, P 0 →
    (∀ x, Gen T E x → P x) →
    (∀ x y, P x → P y → P (x + y)) →
    (∀ (a : ℂ) x, P x → P (a • x)) →
    (∀ x y, P x → P y → P (x.comp y)) → P z

def WOT (T : Theory) (E : T.H → T.U.smooth) (z : T.H →L[ℂ] T.H) : Prop :=
  ∀ n : ℕ, ∀ v w : Fin n → T.H, ∀ ε : ℝ, 0 < ε →
    ∃ y, Poly T E y ∧ ∀ i, ‖⟪w i,z (v i)⟫_ℂ - ⟪w i,y (v i)⟫_ℂ‖ < ε

def SOT (T : Theory) (E : T.H → T.U.smooth) (z : T.H →L[ℂ] T.H) : Prop :=
  ∀ n : ℕ, ∀ v : Fin n → T.H, ∀ ε : ℝ, 0 < ε →
    ∃ y, Poly T E y ∧ ∀ i, ‖z (v i) - y (v i)‖ < ε

def ClosureClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z : T.H →L[ℂ] T.H, (Corner T z ↔ WOT T E z) ∧ (Corner T z ↔ SOT T E z)

def RangeClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ B : T.H →L[ℂ] T.H, Single T B ↔
      ∃! z, WOT T E z ∧ Lifts T z B ∧ ‖B‖ = ‖z‖

#print axioms InvariantClosure.Gen
#print axioms InvariantClosure.Poly
#print axioms InvariantClosure.WOT
#print axioms InvariantClosure.SOT
#print axioms InvariantClosure.ClosureClaim
#print axioms InvariantClosure.RangeClaim
end InvariantClosure
