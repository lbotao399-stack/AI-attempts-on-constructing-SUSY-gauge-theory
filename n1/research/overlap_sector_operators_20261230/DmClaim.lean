import WtStmt

/-!
# Positive functionals dominated by the vacuum on compact polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

def Domination (T : Theory) (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ) : Prop :=
  ∀ A D : localPoly T, (∀ v w : T.U.smooth,
    ⟪(w : T.H),(A.val v : T.H)⟫_ℂ = ⟪(D.val w : T.H),(v : T.H)⟫_ℂ) →
    ∀ X : localPoly T, X.val = D.val * A.val →
    (F X).im = 0 ∧ 0 ≤ (F X).re ∧ (F X).re ≤ c * ‖(A.val T.Ω : T.H)‖ ^ 2

def Interval (T : Theory) (B : T.H →L[ℂ] T.H) (c : ℝ) : Prop :=
  B.adjoint = B ∧ ‖B‖ ≤ c ∧ ∀ v : T.H,
    0 ≤ (⟪v,B v⟫_ℂ).re ∧ (⟪v,B v⟫_ℂ).re ≤ c * ‖v‖ ^ 2

def Represents (T : Theory) (F : localPoly T →ₗ[ℂ] ℂ) (B : T.H →L[ℂ] T.H) : Prop :=
  ∀ A : localPoly T, F A = ⟪(T.Ω : T.H),B (A.val T.Ω : T.H)⟫_ℂ

def Representation : Prop :=
  ∀ {T : Theory}, Seed T → ∀ (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c →
    (Domination T F c ↔ ∃! B, Single T B ∧ Interval T B c ∧ Represents T F B)

def Diagonal : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ∀ E, Projection T E →
    ∀ (F : localPoly T →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c → Domination T F c →
    ∃! z, WOT T E z ∧ Interval T z c ∧
      ∀ A : localPoly T, F A = ⟪(T.Ω : T.H),z (E (A.val T.Ω))⟫_ℂ

#print axioms DominatedState.Domination
#print axioms DominatedState.Interval
#print axioms DominatedState.Represents
#print axioms DominatedState.Representation
#print axioms DominatedState.Diagonal
end DominatedState
