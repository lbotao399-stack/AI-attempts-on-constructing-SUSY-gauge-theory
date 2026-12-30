import ClkClaim

/-!
# The native lattice limit with the exact selected trajectory and central projections
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
namespace ReconstructedSectors
variable {T : Theory}

variable {P : Programme}

def PureWightman (T : Theory) : Prop := Wightman T ∧ Pure T ∧ SeparableSpace T.H

def Readings (M : Mixture) (C : Central M.T) :=
  C.Λ → ∀ k : ℕ, (Fin k → M.T.L) → (Fin k → Fin 4 → ℂ) → ℂ

def asVacua (M : Mixture) (C : Central M.T) (F : C.Λ → Sector M.T)
    (G : Readings M C) : Vacua where
  Λ := C.Λ
  μ := C.μ
  prob := C.prob
  T x := (F x).theory
  read _ := M.read
  W x k V := G x k fun j => M.read (V j)

def Selected {tr : Trajectory} {R : Renormalization tr} (s : Selection R)
    (M : Mixture) (C : Central M.T) (F : C.Λ → Sector M.T) : Prop :=
  PureFibres C F ∧ EventPairing C F ∧ Pairing (family C F) ∧
    (∃ G, IsLatticeLimit (R.sub s.p s.c s.hp s.hc) (asVacua M C F G)) ∧
    ∀ᵐ x ∂C.μ, PureWightman (F x).theory

def ReadClaim : Prop :=
  ∀ {tr : Trajectory} {R : Renormalization tr} (s : Selection R) {G o M}, Built s.S G o M →
    (∀ n, Module.finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim n) ≤
      Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)) →
    ∀ {C : Central M.T} {F : C.Λ → Sector M.T}, PureFibres C F → Selected s M C F

def SelectionClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → FreeLimit P E → ∀ s : Selection P.R,
    ∃ M, Built s.S (E.G s) (E.o s) M ∧ Laws M.T ∧ Spectrum M.T ∧ FieldInjective M.T ∧
      Nonempty (Central M.T) ∧ (∀ C : Central M.T, ∃ F, Selected s M C F) ∧
      (Charges M.T → StressCharge M.T →
        ∀ C : Central M.T, ∃ F, Selected s M C F ∧ Decomposes (family C F))

def PureLimitClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → FreeLimit P E →
    ∀ s : Selection P.R, ∃ v, IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧
      ∀ᵐ x ∂v.μ, PureWightman (v.T x)

#print axioms ReconstructedSectors.PureWightman
#print axioms ReconstructedSectors.Readings
#print axioms ReconstructedSectors.asVacua
#print axioms ReconstructedSectors.Selected
#print axioms ReconstructedSectors.ReadClaim
#print axioms ReconstructedSectors.SelectionClaim
#print axioms ReconstructedSectors.PureLimitClaim
end ReconstructedSectors
