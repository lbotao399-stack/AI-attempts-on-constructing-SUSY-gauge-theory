import VaClaim
import QlData

/-!
# Witnesses for exact factorization on the entire invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

def Chiral (T : Theory) (V : T.L) : Prop := ∀ a, T.δb a V = 0

def Spin (T : Theory) : Prop :=
  ∀ a (v : T.U.smooth), T.U.lor (-1) (T.Q a v) =
    -(T.Q a ⟨T.U.lor (-1) v,PoincareRep.lor_mem v.2 (-1)⟩ : T.H)

def Closed (T : Theory) (v : T.U.smooth) : Prop := ∀ a, T.Qb a v = 0

def SchwartzClaim : Prop :=
  ∀ {T : Theory}, ChargeLift.Data T → EnergyBound T →
    ∀ a V (h : Test), T.Qb a * T.field V h - T.field (T.par V) h * T.Qb a =
      T.field (T.δb a V) h

def ProjectionClaim : Prop :=
  ∀ {T : Theory}, Seed T → ChargeLift.Data T → T.a ≠ 0 →
    ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ v : T.U.smooth, Closed T v → ∀ w : T.H,
      (∀ a (u : T.U.smooth), ⟪w,(T.Qb a u : T.H)⟫_ℂ = 0) →
      ⟪w,(v : T.H)⟫_ℂ = ⟪w,(E v : T.H)⟫_ℂ

def Factors (T : Theory) (E : T.H → T.U.smooth)
    (z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)) (l : List (T.L × Test)) : Prop :=
  ∀ v : T.H, (E ((l.map fun p => T.field p.1 p.2).prod (E v)) : T.H) =
    (l.map fun p => ∫ x, p.2 x).prod • (l.map fun p => z p.1).prod (E v)

def RealClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ChargeLift.Data T → T.a ≠ 0 →
    EnergyBound T → Spin T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z, Values T E z → ∀ l : List (T.L × Test),
      (∀ p ∈ l, Chiral T p.1) → Factors T E z l

def HomogeneousClaim : Prop :=
  ∀ {T : Theory}, Seed T → ChargeLift.Data T → T.a ≠ 0 → EnergyBound T →
    ∀ E : T.H → T.U.smooth, Projection T E → ∀ z, Values T E z →
    ∀ l : List (T.L × Test), (∀ p ∈ l, Chiral T p.1 ∧ Chiral T (T.par p.1)) →
      Factors T E z l

#print axioms ChiralValues.Chiral
#print axioms ChiralValues.Spin
#print axioms ChiralValues.Closed
#print axioms ChiralValues.SchwartzClaim
#print axioms ChiralValues.ProjectionClaim
#print axioms ChiralValues.Factors
#print axioms ChiralValues.RealClaim
#print axioms ChiralValues.HomogeneousClaim
end ChiralValues
