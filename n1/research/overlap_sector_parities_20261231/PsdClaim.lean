import SrkClaim

/-!
# Parity subspaces of a positive-energy representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ParitySectors

variable {T : Theory} {v : T.H} {p : Bool}

def wing (T : Theory) (p : Bool) : Submodule ℂ T.H where
  carrier := {v | T.U.lor (-1) v = if p then -v else v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change T.U.lor (-1) x = _ at hx
    change T.U.lor (-1) y = _ at hy
    change T.U.lor (-1) (x + y) = _
    rw [map_add,hx,hy]
    cases p <;> simp [add_comm]
  smul_mem' := by
    intro a x hx
    change T.U.lor (-1) x = _ at hx
    change T.U.lor (-1) (a • x) = _
    rw [map_smul,hx]
    cases p <;> simp

def SmallOrbitClaim : Prop :=
  ∀ {T : Theory} (D : Submodule ℂ T.H), FiniteDimensional ℂ D →
    ∀ v : T.H, (∀ x, T.U.trans x v ∈ D) → ∀ x, T.U.trans x v = v

def SmallWingClaim : Prop :=
  ∀ {T : Theory} {p : Bool}, FiniteDimensional ℂ (wing T p) →
    ∀ v ∈ wing T p, ∀ x, T.U.trans x v = v

#print axioms ParitySectors.wing
#print axioms ParitySectors.SmallOrbitClaim
#print axioms ParitySectors.SmallWingClaim
end ParitySectors
