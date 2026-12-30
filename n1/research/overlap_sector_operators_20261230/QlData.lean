import VcStatements

/-!
# Charge inputs on a common smooth domain and the assertion there
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

/-- Only diagonal mixed anticommutators and compact variations are required. -/
structure Data (T : Theory) : Prop where
  star : ∀ a (v w : T.U.smooth),
    ⟪(w : T.H),(T.Qb a v : T.H)⟫_ℂ = -⟪(T.Q a w : T.H),(v : T.H)⟫_ℂ
  diagonal : ∀ a, T.Q a * T.Qb a + T.Qb a * T.Q a =
    -(T.a : ℂ) • ∑ μ, pauli μ a a • T.U.P μ
  variation : ∀ a V (h : Test), HasCompactSupport h →
    T.Q a * T.field V h - T.field (T.par V) h * T.Q a = T.field (T.δ a V) h ∧
    T.Qb a * T.field V h - T.field (T.par V) h * T.Qb a = T.field (T.δb a V) h

def KillsFixed : Prop :=
  ∀ {T : Theory}, Data T → ∀ v : T.U.smooth, Fixed T v →
    ∀ a, T.Q a v = 0 ∧ T.Qb a v = 0

def SmoothClaim : Prop :=
  ∀ {T : Theory}, Seed T → Data T → ∀ B : T.H →L[ℂ] T.H, Single T B →
    ∀ v : T.U.smooth, ∃ u : T.U.smooth, (u : T.H) = B (v : T.H) ∧
      ∀ a, B (T.Q a v : T.H) = (T.Q a u : T.H) ∧ B (T.Qb a v : T.H) = (T.Qb a u : T.H)

#print axioms ChargeLift.Data
#print axioms ChargeLift.KillsFixed
#print axioms ChargeLift.SmoothClaim
end ChargeLift
