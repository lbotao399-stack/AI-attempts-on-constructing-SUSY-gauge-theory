import FdHeatClaim

/-!
# Weak Hamiltonian powers characterize the common smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

def WeakPowers (T : Theory) (v : T.H) : Prop :=
  ∀ k : ℕ, ∃ z : T.H, ∀ w : T.U.smooth, ⟪(T.U.energy k w : T.H),v⟫_ℂ = ⟪(w : T.H),z⟫_ℂ

def WeakPowersClaim : Prop :=
  ∀ {T : Theory}, T.U.BorelCalculus → ∀ v : T.H, WeakPowers T v ↔ v ∈ T.U.smooth

def CompleteGraphClaim : Prop :=
  ∀ {T : Theory}, T.U.BorelCalculus → ∀ u : ℕ → T.U.smooth,
    (∀ k, CauchySeq (fun n => (T.U.energy k (u n) : T.H))) →
    ∃ v : T.U.smooth, Converges T u v

def SmoothDenseClaim : Prop :=
  ∀ {T : Theory}, T.U.BorelCalculus → Dense (T.U.smooth : Set T.H)

#print axioms FieldReconstruction.WeakPowers
#print axioms FieldReconstruction.WeakPowersClaim
#print axioms FieldReconstruction.CompleteGraphClaim
#print axioms FieldReconstruction.SmoothDenseClaim
end FieldReconstruction
